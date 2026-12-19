#!/usr/bin/env python3
"""UM slides: editor + presenter for the project video (PySide6). See slides/README.md.
Run: testing/.venv/bin/python testing/slides/slides.py [deck.json] [--present [N]]

Deck = JSON {version, slides: [{background, items: [...]}]} on a 1920x1080 canvas. Item = {id, type, x, y, w, h, step, ...}
with type in text | rect | ellipse | line | arrow | code | image | latex | view3d (fields: DEFAULTS). `step` = the Right-arrow
press of the presenter at which the item appears (0 = with the slide). Paths are stored relative to the deck file,
absolute in memory. One renderer (paint_item) draws the editor canvas, thumbnails and the presenter; view3d items are
live render3d viewers placed over their box in the presenter (a placeholder elsewhere). A zoom item (invisible) makes the
presenter zoom onto its box from its step for `dur` steps. Slide = {background, notes (speaker notes, presenter N window),
transition (fade | none), auto (auto-run seconds per step), items}. Code items may carry `nums` (file line number per code line, None
= elision line, from the line picker) and `focus` (line groups highlighted at the following presenter steps)."""
import os, sys, json, copy, io, math, uuid, argparse, time, subprocess, queue, threading
import shiboken6
HERE = os.path.dirname(os.path.abspath(__file__)); TESTING = os.path.dirname(HERE); REPO = os.path.dirname(os.path.dirname(TESTING))
sys.path.insert(0, TESTING)
from PySide6.QtCore import Qt, QRectF, QRect, QPointF, QTimer, Signal, QSettings, QByteArray, QSize, QVariantAnimation, QItemSelectionModel, QEasingCurve
from PySide6.QtGui import (QColor, QPen, QFont, QFontDatabase, QPainter, QPainterPath, QPainterPathStroker, QPixmap, QIcon,
    QTextDocument, QTextOption, QAbstractTextDocumentLayout, QPalette, QKeySequence, QShortcut, QAction, QPolygonF, QCursor, QRadialGradient, QImage)
from PySide6.QtSvg import QSvgRenderer
from PySide6.QtWidgets import (QApplication, QMainWindow, QWidget, QVBoxLayout, QHBoxLayout, QFormLayout, QSplitter, QListWidget,
    QListWidgetItem, QGraphicsScene, QGraphicsView, QGraphicsItem, QGraphicsRectItem, QScrollArea, QLabel, QSpinBox, QDoubleSpinBox,
    QLineEdit, QPlainTextEdit, QCheckBox, QComboBox, QFontComboBox, QPushButton, QColorDialog, QFileDialog, QInputDialog,
    QMessageBox, QMenu, QAbstractItemView, QToolBar, QDialog, QDialogButtonBox, QTextBrowser)
from pygments import highlight
from pygments.lexers import get_lexer_by_name
from pygments.formatters import HtmlFormatter
from pygments.styles import get_style_by_name, get_all_styles
from pygments.style import Style
from pygments.token import Token
from render3d import view3d
HAS3D = view3d.available()

W, H = 1920, 1080
LANG = {'java': 'java', 'lean': 'lean4', 'c': 'c', 'python': 'python'}
EXT = {'.java': 'java', '.lean': 'lean', '.c': 'c', '.h': 'c', '.py': 'python'}
IMG = ('.png', '.jpg', '.jpeg', '.gif', '.bmp', '.webp', '.svg')
LINES = ('line', 'arrow')
DEFAULTS = {
    'text': dict(w=900, h=120, text='Text (Markdown: **bold**, - bullets, # title)', size=48, color='#202020', align='left', font=''),
    'rect': dict(w=400, h=250, fill='#4a90d9', stroke='#1d4f8a', width=4, radius=12),
    'ellipse': dict(w=300, h=300, fill='#e8a33d', stroke='#8a5a12', width=4),
    'line': dict(w=400, h=0, stroke='#202020', width=6),
    'arrow': dict(w=400, h=0, stroke='#c03030', width=8),
    'code': dict(w=1100, h=500, lang='lean', code='', header='', ref='', size=26, theme='deck', linenos=False, start=1, fit=True, focus='', nums=[]),
    'image': dict(w=800, h=450, path=''),
    'latex': dict(w=700, h=160, tex=r'|v|_1 \leq \frac{4}{13}\,T', color='#202020', usetex=False, align='center'),
    'zoom': dict(w=640, h=360, dur=1),
    'view3d': dict(w=1100, h=650, path='', tick=0, autoplay=False, tps=4.0, controls='none', overlay=False, fast=False, camera=None),
}
COMMON = [('x', 'int'), ('y', 'int'), ('w', 'int'), ('h', 'int'), ('step', 'int')]
FIELDS = {
    'text': [('text', 'text'), ('size', 'int'), ('color', 'color'), ('align', 'choice:left,center,right'), ('font', 'font')],
    'rect': [('fill', 'color'), ('stroke', 'color'), ('width', 'int'), ('radius', 'int')],
    'ellipse': [('fill', 'color'), ('stroke', 'color'), ('width', 'int')],
    'line': [('stroke', 'color'), ('width', 'int')],
    'arrow': [('stroke', 'color'), ('width', 'int')],
    'code': [('lang', 'choice:' + ','.join(LANG)), ('header', 'str'), ('ref', 'str'), ('code', 'code'), ('focus', 'str'), ('size', 'int'),
             ('theme', 'choice:deck,' + ','.join(sorted(get_all_styles()))), ('linenos', 'bool'), ('start', 'int'), ('fit', 'bool')],
    'image': [('path', 'file:Images (' + ' '.join('*' + e for e in IMG) + ')')],
    'latex': [('tex', 'text'), ('color', 'color'), ('usetex', 'bool'), ('align', 'choice:left,center,right')],
    'zoom': [('dur', 'int')],
    'view3d': [('path', 'file:Trace or schematic (*.json *.litematic)'), ('tick', 'int'), ('autoplay', 'bool'), ('tps', 'float'),
               ('controls', 'choice:none,ticks,full'), ('overlay', 'bool'), ('fast', 'bool')],
}
TIPS = {'step': 'appears at this Right-arrow press of the presenter (0 = with the slide)', 'ref': 'shown right of the header (e.g. file:lines)',
        'header': 'code block title (empty header and ref = no header bar)', 'fit': 'shrink the code to fit the box (never enlarges)',
        'start': 'first line number (with linenos)', 'usetex': 'real LaTeX (slower, needs latex + dvipng); off = matplotlib mathtext',
        'tex': 'math, wrapped in $...$ (usetex: $\\displaystyle ...$) unless it contains $; aligned etc. need usetex', 'controls': 'viewer controls inside the box: none, ticks (tick buttons, play, timeline) or full (whole toolbar)',
        'overlay': 'show the viewer text overlay (tick, action)', 'tick': 'tick shown when the item appears', 'autoplay': 'play ticks when it appears',
        'dur': 'presses until the view zooms back out (0 = stays zoomed until the slide ends)', 'text': 'Markdown', 'theme': 'deck = the deck colours of this language (Edit > Code colours...), else a fixed pygments style', 'focus': 'line groups highlighted at the next Right presses after the item appears, e.g. "34-36; 40; " '
        '(group k at the k-th press, the others dimmed; an empty group = no highlight; numbers as shown by linenos)'}
ELIDE = {'java': '// ...', 'c': '// ...', 'python': '# ...', 'lean': '-- ...'}

def new_item(t, **kw):
    return {'id': uuid.uuid4().hex, 'type': t, 'x': 0, 'y': 0, 'step': 0, **copy.deepcopy(DEFAULTS[t]), **kw}
def new_slide(bg='#ffffff'): return {'background': bg, 'notes': '', 'transition': 'fade', 'auto': '4', 'items': []}
def new_deck():
    """code_styles = the Code colours default saved with 'Use as default for new decks' (QSettings), else none."""
    return {'version': 1, 'code_styles': json.loads(QSettings('um', 'slides').value('code_styles', '{}')), 'slides': [new_slide()]}

# ---------------------------------------------------------------- file format
def read_deck(path):
    deck = json.load(open(path, encoding='utf-8')); base = os.path.dirname(os.path.abspath(path)); deck.setdefault('code_styles', {})
    for sl in deck['slides']:
        sl.setdefault('background', '#ffffff'); sl.setdefault('notes', ''); sl.setdefault('transition', 'fade'); sl.setdefault('auto', '4')
        for d in sl['items']:
            for k, v in DEFAULTS[d['type']].items(): d.setdefault(k, copy.deepcopy(v))
            d.setdefault('id', uuid.uuid4().hex); d.setdefault('step', 0)
            if isinstance(d.get('controls'), bool): d['controls'] = 'full' if d['controls'] else 'none'   # decks before the ticks mode
            if d.get('path') and not os.path.isabs(d['path']): d['path'] = os.path.normpath(os.path.join(base, d['path']))
    return deck

def write_deck(path, deck):
    """atomic write; paths relative to the deck's folder."""
    base = os.path.dirname(os.path.abspath(path)); out = copy.deepcopy(deck)
    for sl in out['slides']:
        for d in sl['items']:
            if d.get('path'): d['path'] = os.path.relpath(d['path'], base)
    tmp = path + '.tmp'
    with open(tmp, 'w', encoding='utf-8') as f: json.dump(out, f, indent=1, ensure_ascii=False)
    os.replace(tmp, path)

# ---------------------------------------------------------------- line numbers
def parse_lines(t):
    """'34-36,40' -> {34, 35, 36, 40} (ValueError on bad input)."""
    out = set()
    for part in t.replace(' ', '').split(','):
        if part: a, _, b = part.partition('-'); out |= set(range(int(a), int(b or a) + 1))
    return out

def ranges(ns):
    """sorted line numbers -> '34-36,40'."""
    out, i = [], 0
    while i < len(ns):
        j = i
        while j + 1 < len(ns) and ns[j + 1] == ns[j] + 1: j += 1
        out.append(str(ns[i]) if i == j else '%d-%d' % (ns[i], ns[j])); i = j + 1
    return ','.join(out)

def excerpt(lines, ns, lang, dedent=True):
    """selected file lines (1-based, sorted) -> (code, nums): a gap between runs becomes one elision comment (number None)."""
    E = [l.expandtabs(4) for l in lines]; body = [E[n - 1] for n in ns if E[n - 1].strip()]
    ind = min((len(l) - len(l.lstrip()) for l in body), default=0) if dedent else 0
    code, nums = [], []
    for k, n in enumerate(ns):
        if k and n != ns[k - 1] + 1:
            nxt = E[n - 1][ind:]; code.append(' ' * (len(nxt) - len(nxt.lstrip())) + ELIDE[lang]); nums.append(None)
        code.append(E[n - 1][ind:]); nums.append(n)
    return '\n'.join(code), nums

def shown_nums(d):
    """line number of each code line: the picker's file numbers if they still match the code, else start, start+1, ..."""
    n = d['code'].count('\n') + 1
    return d['nums'] if d['nums'] and len(d['nums']) == n else list(range(d['start'], d['start'] + n))

def focus_groups(d):
    if d['type'] != 'code' or not d['focus'].strip(): return []
    try: return [parse_lines(g) for g in d['focus'].split(';')]
    except ValueError: return []

def active_focus(d, step):
    """highlighted line set at presenter step `step` (None = no highlight; editor and thumbnails pass step None)."""
    G = focus_groups(d); k = 0 if step is None else step - d['step']
    return (G[min(k, len(G)) - 1] or None) if G and k >= 1 else None

def item_steps(d): return d['step'] + (d['dur'] if d['type'] == 'zoom' else len(focus_groups(d)))

# ---------------------------------------------------------------- code colours
# deck['code_styles'] = {lang: {'base': pygments style, 'bg': '#rrggbb' or '', 'colors': {category: '#rrggbb'}}}, used by code
# items with theme 'deck'. A token takes the colour of its most specific category (Name.Function -> function, Name.Variable -> name).
CATS = [('text', [Token.Text]), ('name', [Token.Name]), ('keyword', [Token.Keyword]), ('type', [Token.Keyword.Type, Token.Name.Class]),
        ('function', [Token.Name.Function]), ('builtin', [Token.Name.Builtin]), ('decorator', [Token.Name.Decorator, Token.Name.Attribute]),
        ('string', [Token.Literal.String]), ('number', [Token.Literal.Number]), ('comment', [Token.Comment]),
        ('preprocessor', [Token.Comment.Preproc]), ('operator', [Token.Operator]), ('punctuation', [Token.Punctuation])]
SAMPLES = {
    'lean': '/-- every machine is slow -/\ntheorem speed_bound (T : Nat) : 13 * v ≤ 4 * T := by\n  simp [Nat.add_zero] -- core only\n  exact foo "s"',
    'java': '@Override\npublic static int push(String s, int n) { // limit\n    return s.length() + 12 * n;\n}',
    'c': '#include <stdio.h>\nstatic int push(const char *s, int n) { /* limit */\n    return printf("%s", s) + 12 * n;\n}',
    'python': '@cache\ndef push(s: str, n: int) -> int:  # limit\n    return len(s) + 12 * n + int("3")'}

def category(t):
    """most specific category containing token t (None: root token, which 'text' also colours)."""
    best = None
    for cat, tks in CATS:
        for ct in tks:
            if t in ct and (best is None or len(ct) > best[0]): best = (len(ct), cat)
    return best[1] if best else None

def make_style(c):
    """pygments style class from a code_styles entry (base style with category colours replaced)."""
    base = get_style_by_name(c.get('base') or 'one-dark'); cols = c.get('colors', {}); styles = dict(base.styles)
    toks = set(styles) | {t for _, tks in CATS for t in tks}
    for t in toks:
        cat = category(t) if t is not Token else 'text'
        if cols.get(cat): styles[t] = ' '.join([x for x in styles.get(t, '').split() if not x.startswith('#')] + [cols[cat]])
    return type('DeckStyle', (Style,), {'styles': styles, 'background_color': c.get('bg') or base.background_color})

def code_style(d, cs):
    """pygments style of a code item: its fixed theme, or (theme 'deck') the deck colours of its language."""
    if d['theme'] != 'deck': return get_style_by_name(d['theme'])
    c = (cs or {}).get(d['lang'], {}); return cached(('style', json.dumps(c, sort_keys=True)), lambda: make_style(c))

# ---------------------------------------------------------------- rendering
_cache = {}
def cached(key, make):
    if key not in _cache:
        if len(_cache) > 400: _cache.clear()
        _cache[key] = make()
    return _cache[key]

def mono(px):
    f = QFontDatabase.systemFont(QFontDatabase.FixedFont); f.setPixelSize(max(1, px)); return f

def draw_doc(p, doc, color):
    ctx = QAbstractTextDocumentLayout.PaintContext(); ctx.palette.setColor(QPalette.Text, QColor(color)); doc.documentLayout().draw(p, ctx)

ALIGN = {'left': Qt.AlignLeft, 'center': Qt.AlignHCenter, 'right': Qt.AlignRight}
def text_doc(d):
    def make():
        doc = QTextDocument(); f = QFont(d['font']) if d['font'] else QFont(QApplication.font()); f.setPixelSize(max(1, d['size']))
        doc.setDefaultFont(f); doc.setDocumentMargin(0); o = QTextOption(ALIGN[d['align']]); o.setWrapMode(QTextOption.WordWrap)
        doc.setDefaultTextOption(o); doc.setMarkdown(d['text']); doc.setTextWidth(max(1, d['w'])); return doc
    return cached(('text', d['text'], d['size'], d['align'], d['font'], d['w']), make)

def code_doc(d, cs=None):
    """-> (QTextDocument, background, foreground, rows) for a code item (pygments HTML with inline styles); rows = (y, height) of each line."""
    def make():
        st = code_style(d, cs)
        bg = QColor(st.background_color or '#ffffff'); fg = st.style_for_token(Token.Text).get('color')
        fg = QColor('#' + fg) if fg else QColor('#f0f0f0' if bg.lightness() < 128 else '#202020')
        body = highlight(d['code'] or ' ', get_lexer_by_name(LANG[d['lang']], tabsize=4, stripnl=False), HtmlFormatter(style=st, noclasses=True, nowrap=True))
        lines = (body[:-1] if body.endswith('\n') else body).split('\n')   # one per code line; pygments closes its spans at every line end
        if d['linenos']:
            nums = shown_nums(d); n = max((len(str(x)) for x in nums if x is not None), default=1); dim = QColor(fg); dim.setAlphaF(.45)
            lines = ['<span style="color:%s">%s&nbsp;&nbsp;</span>%s' % (dim.name(QColor.HexArgb), ('' if x is None else str(x)).rjust(n).replace(' ', '&nbsp;'), l)
                     for x, l in zip(nums, lines)]
        doc = QTextDocument(); doc.setDefaultFont(mono(d['size'])); doc.setDocumentMargin(0); doc.setHtml('<pre>%s</pre>' % '\n'.join(lines))
        rows, b, lay = [], doc.begin(), doc.documentLayout()
        while b.isValid():
            y = lay.blockBoundingRect(b).y()
            for j in range(b.layout().lineCount()): ln = b.layout().lineAt(j); rows.append((y + ln.y(), ln.height()))
            b = b.next()
        return doc, bg, fg, rows
    return cached(('code', d['lang'], d['code'], d['theme'], d['size'], d['linenos'], d['start'], tuple(map(str, d['nums'])),
                   json.dumps((cs or {}).get(d['lang']), sort_keys=True) if d['theme'] == 'deck' else ''), make)

def tex_svg(tex, color, usetex):
    """-> QSvgRenderer, or an error string (bad LaTeX)."""
    def make():
        import matplotlib
        from matplotlib.figure import Figure
        s = tex if '$' in tex else '$%s$' % tex if not usetex else '$\\displaystyle %s$' % tex
        try:
            with matplotlib.rc_context({'text.usetex': usetex, 'mathtext.fontset': 'cm', 'svg.fonttype': 'path',
                                        'text.latex.preamble': r'\usepackage{amsmath}\usepackage{amssymb}'}):
                fig = Figure(); fig.text(0, 0, s, fontsize=40, color=color); buf = io.BytesIO()
                fig.savefig(buf, format='svg', bbox_inches='tight', pad_inches=0.03, transparent=True)
        except Exception as e:
            L = str(e).strip().splitlines() or [type(e).__name__]   # latex: the '!' line says what went wrong
            return 'LaTeX error: ' + next((l for l in L if l.startswith('!')), L[0])[:200]
        return QSvgRenderer(QByteArray(buf.getvalue()))
    return cached(('tex', tex, color, usetex), make)

def pixmap(path):
    try: mt = os.path.getmtime(path)
    except OSError: return None
    return cached(('img', path, mt), lambda: QPixmap(path))

def fit(sw, sh, w, h, align='center'):
    k = min(w / sw, h / sh) if sw > 0 and sh > 0 else 1; tw, th = sw * k, sh * k
    x = {'left': 0, 'center': (w - tw) / 2, 'right': w - tw}[align]; return QRectF(x, (h - th) / 2, tw, th)

def placeholder(p, r, txt, bg='#e8e8e8', fg='#606060'):
    p.setPen(QPen(QColor(fg), 2, Qt.DashLine)); p.setBrush(QColor(bg)); p.drawRect(r)
    f = QFont(QApplication.font()); f.setPixelSize(28); p.setFont(f); p.drawText(r.adjusted(12, 12, -12, -12), Qt.AlignCenter | Qt.TextWordWrap, txt)

def mkpen(d):
    if d['width'] <= 0: return QPen(Qt.NoPen)
    pen = QPen(QColor(d['stroke']), d['width']); pen.setJoinStyle(Qt.RoundJoin); pen.setCapStyle(Qt.RoundCap); return pen

def paint_item(p, d, edit=False, step=None, cs=None):
    """draw item d at the origin (caller translates to x, y). edit = editor/thumbnail (view3d drawn as a labelled placeholder);
    step = presenter step (code focus); cs = the deck's code_styles."""
    t, w, h = d['type'], d['w'], d['h']; r = QRectF(0, 0, w, h)
    if t in ('rect', 'ellipse'):
        p.setPen(mkpen(d)); p.setBrush(QColor(d['fill']))
        p.drawRoundedRect(r, d['radius'], d['radius']) if t == 'rect' else p.drawEllipse(r)
    elif t in LINES:
        p.setPen(mkpen(d)); L = math.hypot(w, h)
        if t == 'arrow' and L > 0:
            ux, uy = w / L, h / L; hs = min(L, max(18, d['width'] * 3.5)); base = QPointF(w - ux * hs * .8, h - uy * hs * .8)
            p.drawLine(QPointF(0, 0), base); nx, ny = -uy * hs * .55, ux * hs * .55; b2 = QPointF(w - ux * hs, h - uy * hs)
            p.setPen(Qt.NoPen); p.setBrush(QColor(d['stroke'])); p.drawPolygon(QPolygonF([QPointF(w, h), b2 + QPointF(nx, ny), base, b2 - QPointF(nx, ny)]))
        else: p.drawLine(QPointF(0, 0), QPointF(w, h))
    elif t == 'text':
        draw_doc(p, text_doc(d), d['color'])
    elif t == 'code':
        doc, bg, fg, rows = code_doc(d, cs); rad = 14; path = QPainterPath(); path.addRoundedRect(r, rad, rad)
        p.save(); p.setClipPath(path); p.fillRect(r, bg); top = 0
        if d['header'] or d['ref']:
            top = round(d['size'] * 1.8); p.fillRect(QRectF(0, 0, w, top), bg.lighter(135) if bg.lightness() < 128 else bg.darker(110))
            f = QFont(QApplication.font()); f.setPixelSize(round(d['size'] * .85)); f.setBold(True); p.setFont(f); p.setPen(fg)
            hr = QRectF(18, 0, w - 36, top); p.drawText(hr, Qt.AlignLeft | Qt.AlignVCenter, d['header'])
            p.setFont(mono(round(d['size'] * .72))); c = QColor(fg); c.setAlphaF(.6); p.setPen(c)
            used = p.fontMetrics().horizontalAdvance(d['header']) + 40 if d['header'] else 0
            p.drawText(hr, Qt.AlignRight | Qt.AlignVCenter, p.fontMetrics().elidedText(d['ref'], Qt.ElideLeft, int(max(0, w - 36 - used))))
        pad = 18; aw, ah = w - 2 * pad, h - top - 2 * pad; sz = doc.size()
        k = min(1, aw / max(1, doc.idealWidth()), ah / max(1, sz.height())) if d['fit'] else 1
        p.translate(pad, top + pad); p.scale(k, k); grp = active_focus(d, step); band = [(QRectF(-pad / k, y, (w + 2 * pad) / k, lh), n in grp) for (y, lh), n in zip(rows, shown_nums(d))] if grp else []
        for rr, on in band:
            if on: c = QColor(fg); c.setAlphaF(.12); p.fillRect(rr, c)
        draw_doc(p, doc, fg)
        for rr, on in band:
            if not on: c = QColor(bg); c.setAlphaF(.72); p.fillRect(rr, c)
        p.restore()
    elif t == 'image':
        pm = pixmap(d['path']) if d['path'] else None
        if pm is None or pm.isNull(): placeholder(p, r, 'image\n' + (d['path'] or '(no file)'))
        else: p.drawPixmap(fit(pm.width(), pm.height(), w, h), pm, QRectF(pm.rect()))
    elif t == 'latex':
        rd = tex_svg(d['tex'], d['color'], d['usetex'])
        if isinstance(rd, str): placeholder(p, r, rd, '#fff0f0', '#c03030')
        else: s = rd.defaultSize(); rd.render(p, fit(s.width(), s.height(), w, h, d['align']))
    elif t == 'zoom':
        if edit:
            pen = QPen(QColor('#ff8c00'), 3, Qt.DashLine); pen.setCosmetic(True); p.setPen(pen); p.setBrush(QColor(255, 140, 0, 25)); p.drawRect(r)
            f = QFont(QApplication.font()); f.setPixelSize(max(14, min(28, round(h / 8)))); p.setFont(f); p.setPen(QColor('#ff8c00'))
            p.drawText(r.adjusted(8, 4, -8, -4), Qt.AlignLeft | Qt.AlignTop, 'zoom @ step %d%s' % (d['step'], ', out at %d' % (d['step'] + d['dur']) if d['dur'] else ''))
    elif t == 'view3d':
        p.setPen(Qt.NoPen); p.setBrush(QColor('#1e1e24')); p.drawRect(r)
        msg = '3D view\n%s\ntick %d%s%s' % (os.path.basename(d['path']) or '(no file)', d['tick'], ', autoplay' if d['autoplay'] else '', ', saved camera' if d['camera'] else '') if edit else \
              ('' if HAS3D and os.path.exists(d['path']) else '3D viewer unavailable' if not HAS3D else 'missing: ' + d['path'])
        if msg: p.setPen(QColor('#b0b0c0')); f = QFont(QApplication.font()); f.setPixelSize(30); p.setFont(f); p.drawText(r, Qt.AlignCenter | Qt.TextWordWrap, msg)
        if edit and d['controls'] != 'none':   # where the viewer's controls will sit: toolbar + timeline on top (about 70 px at 1080p)
            cr = QRectF(0, 0, w, min(h, 70)); p.fillRect(cr, QColor('#3a3a44')); p.setPen(QColor('#d0d0e0'))
            f = QFont(QApplication.font()); f.setPixelSize(22); p.setFont(f)
            p.drawText(cr.adjusted(12, 0, -12, 0), Qt.AlignLeft | Qt.AlignVCenter, '|<   << tick   < action   action >   tick >>   Play   tick 0 / n' +
                       ('   tps  trigger  compare  follow  fast  x y z' if d['controls'] == 'full' else '') + '\n' + '-' * 60 + ' timeline')

def paint_slide(p, sl, upto=None, edit=False, cs=None):
    p.fillRect(QRectF(0, 0, W, H), QColor(sl['background']))
    for d in sl['items']:
        if upto is None or d['step'] <= upto:
            p.save(); p.translate(d['x'], d['y']); paint_item(p, d, edit, upto, cs); p.restore()

def hints(p): p.setRenderHints(QPainter.Antialiasing | QPainter.SmoothPixmapTransform | QPainter.TextAntialiasing)

def thumb(sl, cs, w=192):
    pm = QPixmap(w, w * H // W); p = QPainter(pm); hints(p); p.scale(w / W, w / W); paint_slide(p, sl, edit=True, cs=cs); p.end(); return QIcon(pm)

# ---------------------------------------------------------------- presenter
def zoom_rect(d):
    """16:9 view rectangle (x, y, w, h) around a zoom item's box, slide coords, shifted inside the slide."""
    x, y, w, h = d['x'], d['y'], max(10, d['w']), max(10, d['h'])
    if w / h > W / H: h2 = w * H / W; y -= (h2 - h) / 2; h = h2
    else: w2 = h * W / H; x -= (w2 - w) / 2; w = w2
    x = min(max(x, 0), W - w) if w <= W else (W - w) / 2   # stay inside the slide (no black border) when it fits
    y = min(max(y, 0), H - h) if h <= H else (H - h) / 2
    return (x, y, w, h)

def active_zoom(sl, step):
    """view rectangle at presenter step: the latest-starting active zoom item, else the whole slide."""
    zs = [d for d in sl['items'] if d['type'] == 'zoom' and d['step'] <= step and (d['dur'] == 0 or step < d['step'] + d['dur'])]
    return zoom_rect(max(zs, key=lambda d: d['step'])) if zs else (0, 0, W, H)

def step_seconds(sl, step):
    """auto-run duration of a step: slide 'auto' = '4' or '3, 6, 2' (per step, the last value repeats)."""
    try: v = [float(x) for x in sl['auto'].replace(';', ',').split(',') if x.strip()]
    except ValueError: v = []
    return max(.2, (v[min(step, len(v) - 1)] if v else 4.0))

def audio_sources():
    """PulseAudio / PipeWire source names (pactl), monitors last."""
    try: out = subprocess.run(['pactl', 'list', 'short', 'sources'], capture_output=True, text=True, timeout=5).stdout
    except Exception: return []
    names = [l.split('\t')[1] for l in out.splitlines() if '\t' in l]
    return sorted(names, key=lambda n: n.endswith('.monitor'))

class Recorder:
    """presenter window -> MP4 (ffmpeg, libx264), in real time: frames are grabbed from the screen (what is shown, 3D views,
    pen and laser included, the mouse cursor not) and repeated or dropped to follow the wall clock. audio = a PulseAudio source
    name (microphone) or None. Keep the presenter window unobstructed while recording."""
    FPS = 30
    def __init__(s, win, path, audio=None):
        s.win = win; s.path = path; img = s.grab(); s.w, s.h = img.width() & ~1, img.height() & ~1
        cmd = ['ffmpeg', '-y', '-loglevel', 'error', '-f', 'rawvideo', '-pix_fmt', 'bgra', '-s', '%dx%d' % (s.w, s.h), '-r', str(s.FPS), '-i', '-']
        if audio: cmd += ['-f', 'pulse', '-i', audio, '-c:a', 'aac', '-b:a', '160k']
        os.makedirs(os.path.dirname(path) or '.', exist_ok=True)
        s.proc = subprocess.Popen(cmd + ['-c:v', 'libx264', '-preset', 'veryfast', '-crf', '18', '-pix_fmt', 'yuv420p', '-shortest', path], stdin=subprocess.PIPE)
        s.q = queue.Queue(maxsize=90); s.th = threading.Thread(target=s.write, daemon=True); s.th.start()
        s.t0 = time.monotonic(); s.n = 0; s.timer = QTimer(); s.timer.timeout.connect(s.tick); s.timer.start(1000 // s.FPS)
    def grab(s): return s.win.screen().grabWindow(s.win.winId()).toImage().convertToFormat(QImage.Format_ARGB32)   # = bgra bytes
    def tick(s):
        due = int((time.monotonic() - s.t0) * s.FPS) + 1
        if due <= s.n: return
        img = s.grab()
        if (img.width(), img.height()) != (s.w, s.h): img = img.scaled(s.w, s.h) if img.width() < s.w or img.height() < s.h else img.copy(0, 0, s.w, s.h)
        b = bytes(img.constBits())[:s.w * s.h * 4]
        for _ in range(due - s.n): s.q.put(b)
        s.n = due
    def write(s):
        while (b := s.q.get()) is not None:
            try: s.proc.stdin.write(b)
            except (BrokenPipeError, ValueError): return
    def stop(s):
        """-> output path (the file is complete when this returns)."""
        s.timer.stop(); s.q.put(None); s.th.join()
        try: s.proc.stdin.close()
        except BrokenPipeError: pass
        s.proc.wait(); return s.path

class Dot(QWidget):
    """laser pointer: a red dot above everything (3D views included), moved by polling the cursor."""
    R = 18
    def __init__(s, parent):
        super().__init__(parent); s.setAttribute(Qt.WA_TransparentForMouseEvents); s.resize(2 * s.R, 2 * s.R); s.hide()
    def paintEvent(s, _):
        p = QPainter(s); p.setRenderHint(QPainter.Antialiasing); g = QRadialGradient(s.R, s.R, s.R)
        g.setColorAt(0, QColor(255, 60, 60)); g.setColorAt(.4, QColor(255, 20, 20, 200)); g.setColorAt(1, QColor(255, 0, 0, 0))
        p.setPen(Qt.NoPen); p.setBrush(g); p.drawEllipse(s.rect())

class Ink(QWidget):
    """drawing layer over the whole presenter (3D views included). mode None = mouse passes through, 'pen' or 'marker'."""
    COLORS = ['#ff3030', '#ffd000', '#30d050', '#3090ff', '#ffffff']
    def __init__(s, parent):
        super().__init__(parent); s.strokes = []; s.color = s.COLORS[0]; s.set_mode(None)
    def set_mode(s, m):
        s.mode = m; s.setAttribute(Qt.WA_TransparentForMouseEvents, m is None); s.setCursor(Qt.CrossCursor if m else Qt.ArrowCursor)
    def clear(s): s.strokes = []; s.update()
    def undo(s): s.strokes and s.strokes.pop(); s.update()
    def mousePressEvent(s, e):
        if e.button() == Qt.LeftButton: s.strokes.append((s.mode, s.color, [e.position()])); s.update()
    def mouseMoveEvent(s, e):
        if s.strokes and e.buttons() & Qt.LeftButton: s.strokes[-1][2].append(e.position()); s.update()
    def paintEvent(s, _):
        p = QPainter(s); p.setRenderHint(QPainter.Antialiasing); p.setBrush(Qt.NoBrush)
        for mode, col, pts in s.strokes:
            c = QColor(col); w = max(3, s.height() / 200)
            if mode == 'marker': c.setAlphaF(.35); w *= 6
            pen = QPen(c, w); pen.setCapStyle(Qt.RoundCap); pen.setJoinStyle(Qt.RoundJoin); p.setPen(pen)
            path = QPainterPath(pts[0]); path.lineTo(pts[0] + QPointF(.01, 0))
            for q in pts[1:]: path.lineTo(q)
            p.drawPath(path)

class Notes(QWidget):
    """speaker notes window (presenter key N; put it on another screen): slide / step, elapsed time (T resets), auto-run and
    recording state, notes, next view."""
    PW = 384
    def __init__(s, pr):
        super().__init__(); s.pr = pr; s.t0 = time.monotonic(); s.state = None; s.setWindowTitle('UM slides - notes'); s.resize(1000, 560)
        v = QVBoxLayout(s); s.head = QLabel(); s.head.setTextFormat(Qt.RichText); f = s.head.font(); f.setPointSize(16); s.head.setFont(f); v.addWidget(s.head)
        h = QHBoxLayout(); v.addLayout(h, 1); s.text = QTextBrowser(); f = s.text.font(); f.setPointSize(18); s.text.setFont(f); h.addWidget(s.text, 3)
        r = QVBoxLayout(); r.addWidget(QLabel('next:')); s.next = QLabel(); s.next.setFixedSize(s.PW, s.PW * H // W); r.addWidget(s.next); r.addStretch(1); h.addLayout(r, 2)
        s.clock = QTimer(s); s.clock.timeout.connect(s.refresh); s.clock.start(500); pr.keys(s, notes=True); s.refresh()
    def reset_clock(s): s.t0 = time.monotonic(); s.refresh()
    def refresh(s):
        pr = s.pr; e = int(time.monotonic() - s.t0)
        s.head.setText('slide %d / %d    step %d / %d    %02d:%02d%s%s' % (pr.i + 1, len(pr.deck['slides']), pr.step, pr.last(), e // 60, e % 60,
                       '    AUTO' if pr.auto else '', '    <b style="color:#d02020">● REC</b>' if pr.rec else ''))
        if s.state == (pr.i, pr.step): return
        s.state = (pr.i, pr.step); s.text.setMarkdown(pr.slide()['notes'] or '*(no notes: add them in the editor, slide properties)*')
        nx = pr.nxt(1); pm = QPixmap(s.PW, s.PW * H // W); pm.fill(Qt.black)
        if nx != s.state:
            p = QPainter(pm); hints(p); p.scale(s.PW / W, s.PW / W); paint_slide(p, pr.slide(nx[0]), nx[1], edit=True, cs=pr.deck['code_styles']); p.end()
        s.next.setPixmap(pm)

class Presenter(QWidget):
    """Left/Right (PgUp/PgDn, Space, Backspace) = previous/next step or slide, Home/End, Esc = close, F/F11 = fullscreen,
    N = notes window, T = reset its clock, L = laser pointer (the cursor also hides after 2 s still);
    pen: D = pen, H = highlighter (again = off), 1-5 = colour, Ctrl+Z = undo stroke, C = clear (drawings clear at the next step);
    A = auto-run (slide 'auto' seconds per step), F9 = record the window to MP4, Shift+F9 = record with the audio source;
    3D view of the slide: Up/Down = next/previous tick, Shift+Up/Down = action, P = play/pause, R = back to its start (tick, camera)."""
    closed = Signal(int)
    FADE, ZOOM = 350, 650   # ms
    def __init__(s, deck, i=0, path=None):
        super().__init__(); s.deck = deck; s.path = path; s.i = max(0, min(i, len(deck['slides']) - 1)); s.step = 0; s.views = {}; s.shown = set()
        s.setWindowTitle('UM slides'); s.setAttribute(Qt.WA_DeleteOnClose); s.resize(1280, 720)
        s.old = None; s.fade = 1.0; s.anim = QVariantAnimation(s); s.anim.setStartValue(0.0); s.anim.setEndValue(1.0); s.anim.setDuration(s.FADE)
        s.anim.valueChanged.connect(lambda t: (setattr(s, 'fade', t), s.update())); s.anim.finished.connect(lambda: (setattr(s, 'old', None), s.update()))
        s.view = active_zoom(s.slide(), 0); s.z0 = s.z1 = s.view; s.zanim = QVariantAnimation(s); s.zanim.setStartValue(0.0); s.zanim.setEndValue(1.0)
        s.zanim.setDuration(s.ZOOM); s.zanim.setEasingCurve(QEasingCurve.InOutCubic); s.zanim.valueChanged.connect(s.zoom_to)
        s.notes = None; s.ink = Ink(s); s.dot = Dot(s); s.laser = False; s.blank = False; s.cpos = None; s.still = time.monotonic()
        s.poll = QTimer(s); s.poll.timeout.connect(s.pointer); s.poll.start(16)
        s.auto = False; s.quit_at_end = False; s.atimer = QTimer(s); s.atimer.setSingleShot(True); s.atimer.timeout.connect(s.auto_next); s.rec = None
        s.keys(s); s.place()
    def keys(s, w, notes=False):
        """the presenter keys, as window shortcuts of w (presenter or notes window): they also fire while a 3D view has focus."""
        tbl = [(('Right', 'PgDown', 'Space', 'Return', 'Enter'), lambda: s.move(1)), (('Left', 'PgUp', 'Backspace'), lambda: s.move(-1)),
               (('Home',), lambda: s.go(0, 0)), (('End',), lambda: s.go(len(s.deck['slides']) - 1, 0)), (('Esc',), w.hide if notes else s.close),
               (('F', 'F11'), lambda: w.showNormal() if w.isFullScreen() else w.showFullScreen()), (('N',), s.toggle_notes),
               (('T',), lambda: s.notes and s.notes.reset_clock()), (('L',), s.toggle_laser),
               (('D',), lambda: s.pen('pen')), (('H',), lambda: s.pen('marker')), (('C',), s.ink.clear), (('Ctrl+Z',), s.ink.undo),
               (('A',), s.toggle_auto), (('F9',), lambda: s.toggle_rec(False)), (('Shift+F9',), lambda: s.toggle_rec(True)),
               (('Up',), lambda: s.on3d(lambda v, d: v.tick(1))), (('Down',), lambda: s.on3d(lambda v, d: v.tick(-1))),
               (('Shift+Up',), lambda: s.on3d(lambda v, d: v.action(1))), (('Shift+Down',), lambda: s.on3d(lambda v, d: v.action(-1))),
               (('P',), lambda: s.on3d(lambda v, d: v.play())), (('R',), lambda: s.on3d(s.restart))]
        tbl += [((str(n + 1),), lambda c=c: setattr(s.ink, 'color', c)) for n, c in enumerate(Ink.COLORS)]
        for keys, f in tbl:
            for k in keys: QShortcut(QKeySequence(k), w, activated=f)
    def slide(s, i=None): return s.deck['slides'][s.i if i is None else i]
    def last(s, i=None): return max((item_steps(d) for d in s.slide(i)['items']), default=0)
    def nxt(s, d):
        """(slide, step) one Right (d = 1) or Left (d = -1) press away; going back into a slide shows it complete."""
        if d > 0:
            if s.step < s.last(): return s.i, s.step + 1
            if s.i + 1 < len(s.deck['slides']): return s.i + 1, 0
        else:
            if s.step > 0: return s.i, s.step - 1
            if s.i > 0: return s.i - 1, s.last(s.i - 1)
        return s.i, s.step
    def go(s, i, step):
        if (i, step) == (s.i, s.step): return
        z = active_zoom(s.slide(i), step); zoom = i == s.i and z != s.z1   # a zoom change within the slide animates instead of fading
        old = s.frame() if s.isVisible() and not zoom and s.slide(i)['transition'] == 'fade' else None
        s.i, s.step = i, step; s.ink.clear()
        if zoom: s.z0, s.z1 = s.view, z; s.zanim.stop(); s.zanim.start()
        else: s.zanim.stop(); s.view = s.z0 = s.z1 = z
        s.place()
        if old is not None: s.old = old; s.fade = 0.0; s.anim.stop(); s.anim.start()
        if s.notes: s.notes.refresh()
        if s.auto: s.atimer.start(int(step_seconds(s.slide(), s.step) * 1000))
    def move(s, d): s.go(*s.nxt(d))
    def jump(s, i): s.go(i, 0)
    def zoom_to(s, t): s.view = tuple(a + (b - a) * t for a, b in zip(s.z0, s.z1)); s.layout3d(); s.update()
    def geom(s):
        """slide -> widget: scale k and offset (ox, oy) showing the view rectangle."""
        vx, vy, vw, vh = s.view; k = min(s.width() / vw, s.height() / vh)
        return k, (s.width() - vw * k) / 2 - vx * k, (s.height() - vh * k) / 2 - vy * k
    def draw(s, p):
        hints(p); p.fillRect(QRectF(0, 0, s.width(), s.height()), Qt.black); k, ox, oy = s.geom()
        p.save(); p.translate(ox, oy); p.scale(k, k); p.setClipRect(QRectF(0, 0, W, H).intersected(QRectF(*s.view)))
        paint_slide(p, s.slide(), s.step, cs=s.deck['code_styles']); p.restore()
    def frame(s):
        """the current slide as a pixmap (fade source; 3D views are native widgets and not in it)."""
        r = s.devicePixelRatioF(); pm = QPixmap(round(s.width() * r), round(s.height() * r)); pm.setDevicePixelRatio(r)
        p = QPainter(pm); s.draw(p); p.end(); return pm
    def paintEvent(s, _):
        p = QPainter(s); s.draw(p)
        if s.old is not None: p.setOpacity(1 - s.fade); p.drawPixmap(0, 0, s.old)
    def resizeEvent(s, e): s.ink.setGeometry(s.rect()); s.place()
    def viewer(s, d):
        if d['id'] not in s.views:
            v = None
            if HAS3D and os.path.exists(d['path']):
                v = view3d.Viewer3D(d['path']); v.setParent(s); v.embed(d['controls'], d['overlay'])
                v.tps.setValue(d['tps']); v.fast.setChecked(d['fast']); v.hide()
            s.views[d['id']] = v
        return s.views[d['id']]
    def visible3d(s): return [d for d in s.slide()['items'] if d['type'] == 'view3d' and d['step'] <= s.step]
    def restart(s, v, d):
        v.go(d['tick'], None)
        if d['camera']: v.set_camera(d['camera'])
    def layout3d(s):
        k, ox, oy = s.geom()
        for d in s.visible3d():
            v = s.views.get(d['id'])
            if v: v.setGeometry(QRect(round(ox + d['x'] * k), round(oy + d['y'] * k), round(d['w'] * k), round(d['h'] * k)))
    def place(s):
        """show the 3D viewers of the visible items over their boxes; a viewer that just appeared restarts (tick, camera, autoplay)."""
        now = set()
        for d in s.visible3d():
            v = s.viewer(d)
            if not v: continue
            now.add(d['id'])
            if d['id'] not in s.shown:
                s.restart(v, d); v.timer.start() if d['autoplay'] else v.timer.stop()
            v.show(); v.raise_()
        for i, v in s.views.items():
            if v and i not in now: v.timer.stop(); v.hide()
        s.shown = now; s.layout3d(); s.ink.raise_(); s.dot.raise_(); s.update()
        if s.i + 1 < len(s.deck['slides']): QTimer.singleShot(500, s, lambda j=s.i + 1: [s.viewer(d) for d in s.slide(j)['items'] if d['type'] == 'view3d'])
    def on3d(s, f):
        """f(viewer, item) on the first visible 3D view of the slide."""
        d = next((d for d in s.visible3d() if s.views.get(d['id'])), None)
        if d: f(s.views[d['id']], d)
    def toggle_notes(s):
        if s.notes is None: s.notes = Notes(s)
        s.notes.setVisible(not s.notes.isVisible()); s.notes.refresh()
    def toggle_laser(s): s.laser = not s.laser; s.dot.setVisible(s.laser); s.pointer()
    def pen(s, m): s.ink.set_mode(None if s.ink.mode == m else m)
    def pointer(s):
        """laser dot follows the cursor; the cursor is hidden while the laser is on or after 2 s without moving (not with the pen)."""
        g = QCursor.pos(); t = time.monotonic()
        if g != s.cpos: s.cpos = g; s.still = t
        if s.laser: q = s.mapFromGlobal(g); s.dot.move(q.x() - Dot.R, q.y() - Dot.R)
        s.set_blank(s.isActiveWindow() and (s.laser or (t - s.still > 2 and s.ink.mode is None)))
    def set_blank(s, on):
        if on != s.blank:
            s.blank = on; QApplication.setOverrideCursor(Qt.BlankCursor) if on else QApplication.restoreOverrideCursor()
    def toggle_auto(s):
        s.auto = not s.auto
        if s.auto: s.atimer.start(int(step_seconds(s.slide(), s.step) * 1000))
        else: s.atimer.stop()
        s.title()
    def auto_next(s):
        if s.nxt(1) != (s.i, s.step): s.move(1)
        else:
            s.auto = False; s.title()
            if s.quit_at_end: s.close()
    def toggle_rec(s, audio):
        if s.rec: print('recorded', s.rec.stop(), flush=True); s.rec = None
        else:
            src = QSettings('um', 'slides').value('audio', '') if audio else None
            if audio and not src: print('no audio source set (editor: Present > Recording audio source...): recording video only', flush=True)
            name = os.path.splitext(os.path.basename(s.path or 'slides'))[0] + time.strftime('_%Y%m%d_%H%M%S.mp4')
            s.start_rec(os.path.join(os.path.dirname(os.path.abspath(s.path or 'x')), 'recordings', name), src or None)
        s.title()
    def start_rec(s, out, audio=None): s.rec = Recorder(s, out, audio); print('recording', out, flush=True)
    def title(s):
        s.setWindowTitle('UM slides' + ('  [auto]' if s.auto else '') + ('  ● REC' if s.rec else ''))
        if s.notes: s.notes.state = None; s.notes.refresh()
    def closeEvent(s, e):
        s.poll.stop(); s.atimer.stop(); s.set_blank(False)
        if s.rec: print('recorded', s.rec.stop(), flush=True); s.rec = None
        if s.notes: s.notes.close()
        for v in s.views.values():
            if v: v.timer.stop()
        s.closed.emit(s.i); super().closeEvent(e)

# ---------------------------------------------------------------- editor canvas
class SItem(QGraphicsItem):
    """one deck item on the editor canvas; d is the deck's own dict (edited in place). Drag = move, blue square = resize/end point."""
    G = 26
    def __init__(s, d, ed):
        super().__init__(); s.d = d; s.ed = ed; s.rs = False
        s.setFlags(QGraphicsItem.ItemIsMovable | QGraphicsItem.ItemIsSelectable | QGraphicsItem.ItemSendsGeometryChanges)
        s.setPos(d['x'], d['y'])
    def line(s): return s.d['type'] in LINES
    def grip(s): g = s.G; return QRectF(s.d['w'] - g / 2, s.d['h'] - g / 2, g, g)
    def boundingRect(s):
        w, h = s.d['w'], s.d['h']; m = s.d.get('width', 0) * 2 + s.G
        return QRectF(min(0, w), min(0, h), abs(w), abs(h)).adjusted(-m, -m, m, m)
    def shape(s):
        path = QPainterPath()
        if s.line():
            path.moveTo(0, 0); path.lineTo(s.d['w'], s.d['h']); st = QPainterPathStroker(); st.setWidth(max(30, s.d['width'] + 20)); path = st.createStroke(path)
        else: path.addRect(QRectF(0, 0, s.d['w'], s.d['h']))
        path.addRect(s.grip()); return path
    def paint(s, p, *_):
        paint_item(p, s.d, True, None, s.ed.deck['code_styles'])
        if s.isSelected():
            pen = QPen(QColor('#2080ff'), 2, Qt.DashLine); pen.setCosmetic(True); p.setPen(pen); p.setBrush(Qt.NoBrush)
            if not s.line(): p.drawRect(QRectF(0, 0, s.d['w'], s.d['h']))
            p.setPen(Qt.NoPen); p.setBrush(QColor('#2080ff')); p.drawRect(s.grip())
    def sync(s): s.prepareGeometryChange(); s.setPos(s.d['x'], s.d['y']); s.update()
    def mousePressEvent(s, e):
        if e.button() == Qt.LeftButton and s.grip().contains(e.pos()): s.rs = True; s.ed.scene.clearSelection(); s.setSelected(True); e.accept()
        else: super().mousePressEvent(e)
    def mouseMoveEvent(s, e):
        if not s.rs: return super().mouseMoveEvent(e)
        w, h = e.pos().x(), e.pos().y()
        if s.line():
            if e.modifiers() & Qt.ShiftModifier:   # snap to horizontal / vertical / 45 degrees
                a = round(math.atan2(h, w) / (math.pi / 4)) * math.pi / 4; L = math.hypot(w, h); w, h = L * math.cos(a), L * math.sin(a)
        else:
            w, h = max(10, w), max(10, h)
            if e.modifiers() & Qt.ShiftModifier and s.d['h']: h = w * s.d['h'] / s.d['w']   # keep aspect
        s.prepareGeometryChange(); s.d['w'], s.d['h'] = round(w), round(h); s.update(); s.ed.item_changed(s)
    def mouseReleaseEvent(s, e):
        if s.rs: s.rs = False; e.accept()
        else: super().mouseReleaseEvent(e)
    def itemChange(s, ch, v):
        if ch == QGraphicsItem.ItemPositionHasChanged and s.scene():
            s.d['x'], s.d['y'] = round(s.pos().x()), round(s.pos().y()); s.ed.item_changed(s)
        return super().itemChange(ch, v)

class Canvas(QGraphicsView):
    def __init__(s, ed):
        super().__init__(ed.scene); s.ed = ed; hints(s); s.setDragMode(QGraphicsView.RubberBandDrag); s.setAcceptDrops(True)
        s.setHorizontalScrollBarPolicy(Qt.ScrollBarAlwaysOff); s.setVerticalScrollBarPolicy(Qt.ScrollBarAlwaysOff)
    def resizeEvent(s, e): super().resizeEvent(e); s.fitInView(s.sceneRect(), Qt.KeepAspectRatio)
    def showEvent(s, e): super().showEvent(e); s.fitInView(s.sceneRect(), Qt.KeepAspectRatio)
    def keyPressEvent(s, e):
        k = e.key(); n = 10 if e.modifiers() & Qt.ShiftModifier else 1
        mv = {Qt.Key_Left: (-n, 0), Qt.Key_Right: (n, 0), Qt.Key_Up: (0, -n), Qt.Key_Down: (0, n)}.get(k)
        if mv and s.ed.selected():
            for it in s.ed.selected(): it.d['x'] += mv[0]; it.d['y'] += mv[1]; it.sync()
            s.ed.item_changed(s.ed.selected()[0])
        elif k in (Qt.Key_Delete, Qt.Key_Backspace): s.ed.delete()
        else: super().keyPressEvent(e)
    def contextMenuEvent(s, e):
        it = s.itemAt(e.pos())
        if isinstance(it, SItem) and not it.isSelected(): s.ed.scene.clearSelection(); it.setSelected(True)
        s.ed.at = s.mapToScene(e.pos()); s.ed.ctx_menu().exec(e.globalPos()); s.ed.at = None
    def dragEnterEvent(s, e): e.acceptProposedAction() if e.mimeData().hasUrls() else super().dragEnterEvent(e)
    def dragMoveEvent(s, e): e.acceptProposedAction() if e.mimeData().hasUrls() else super().dragMoveEvent(e)
    def dropEvent(s, e):
        if not e.mimeData().hasUrls(): return super().dropEvent(e)
        s.ed.at = s.mapToScene(e.position().toPoint())
        for u in e.mimeData().urls():
            if u.isLocalFile(): s.ed.add_file(u.toLocalFile())
        s.ed.at = None; e.acceptProposedAction()

# ---------------------------------------------------------------- line picker
class LinePicker(QDialog):
    """a file's lines to pick from: click / drag = lines, Shift+click = up to here, Ctrl+click = add or remove one line or run.
    Find: Enter = next match (the selection stays). other = True when the user asked for another file."""
    def __init__(s, parent, path, pre=()):
        super().__init__(parent); s.setWindowTitle('Pick lines - ' + path); s.resize(1100, 820); s.other = False; s.hit = -1
        s.L = open(path, encoding='utf-8', errors='replace').read().splitlines()
        v = QVBoxLayout(s); top = QHBoxLayout(); v.addLayout(top)
        s.find = QLineEdit(); s.find.setPlaceholderText('find (Enter = next match)'); s.find.returnPressed.connect(s.search); top.addWidget(s.find, 1)
        s.line = QSpinBox(); s.line.setRange(1, max(1, len(s.L))); s.line.setPrefix('go to line '); s.line.editingFinished.connect(lambda: s.show_line(s.line.value()))
        top.addWidget(s.line); b = QPushButton('Other file...'); b.clicked.connect(lambda: (setattr(s, 'other', True), s.reject())); top.addWidget(b)
        s.list = QListWidget(); s.list.setSelectionMode(QAbstractItemView.ExtendedSelection); s.list.setFont(mono(14)); s.list.setUniformItemSizes(True)
        n = len(str(len(s.L))); s.list.addItems(['%*d   %s' % (n, i + 1, l.expandtabs(4)) for i, l in enumerate(s.L)]); v.addWidget(s.list, 1)
        s.info = QLabel(); v.addWidget(s.info); bot = QHBoxLayout(); v.addLayout(bot)
        s.dedent = QCheckBox('remove common indentation'); s.dedent.setChecked(True); bot.addWidget(s.dedent); bot.addStretch(1)
        bb = QDialogButtonBox(QDialogButtonBox.Ok | QDialogButtonBox.Cancel); bb.accepted.connect(s.accept); bb.rejected.connect(s.reject); bot.addWidget(bb)
        for x in pre:
            if 1 <= x <= len(s.L): s.list.item(x - 1).setSelected(True)
        s.list.itemSelectionChanged.connect(s.update_info); s.update_info()
        if pre: QTimer.singleShot(0, lambda: s.show_line(min(pre)))
    def picked(s): return sorted(ix.row() + 1 for ix in s.list.selectionModel().selectedRows())
    def update_info(s):
        ns = s.picked(); s.info.setText('%d lines selected: %s   (gaps become a "..." comment line)' % (len(ns), ranges(ns)) if ns else 'nothing selected = the whole file')
    def show_line(s, n):
        it = s.list.item(n - 1)
        if it: s.list.scrollToItem(it, QAbstractItemView.PositionAtCenter); s.list.setCurrentItem(it, QItemSelectionModel.NoUpdate)
    def search(s):
        t = s.find.text().lower(); N = len(s.L)
        if not t or not N: return
        for k in range(1, N + 1):
            i = (s.hit + k) % N
            if t in s.L[i].lower(): s.hit = i; return s.show_line(i + 1)
        s.info.setText('not found: ' + s.find.text())

# ---------------------------------------------------------------- code colours dialog
class CodeColors(QDialog):
    """deck colours per language (code items with theme 'deck'): base style, background, a colour per token category, live preview."""
    def __init__(s, parent, styles, lang='lean'):
        super().__init__(parent); s.setWindowTitle('Code colours'); s.resize(1150, 640); s.cs = copy.deepcopy(styles)
        h = QHBoxLayout(s); left = QFormLayout(); h.addLayout(left); right = QVBoxLayout(); h.addLayout(right, 1)
        s.lang = QComboBox(); s.lang.addItems(list(LANG)); s.lang.setCurrentText(lang); s.lang.currentTextChanged.connect(s.fill); left.addRow('language', s.lang)
        s.base = QComboBox(); s.base.addItems(sorted(get_all_styles())); s.base.currentTextChanged.connect(lambda t: s.set('base', t)); left.addRow('base style', s.base)
        s.btn = {}
        for cat in ['background'] + [c for c, _ in CATS]:
            b = QPushButton(); b.clicked.connect(lambda _=0, c=cat: s.pick(c)); x = QPushButton('reset'); x.clicked.connect(lambda _=0, c=cat: s.pick(c, reset=True))
            row = QHBoxLayout(); row.addWidget(b, 1); row.addWidget(x); left.addRow(cat, row); s.btn[cat] = b
        b = QPushButton('Copy to all languages'); b.setToolTip('this language\'s base style and colours for Java, Lean, C and Python'); b.clicked.connect(s.copy_all); left.addRow(b)
        b = QPushButton('Use as default for new decks'); b.clicked.connect(lambda: QSettings('um', 'slides').setValue('code_styles', json.dumps(s.cs))); left.addRow(b)
        s.prev = QLabel(); s.prev.setMinimumSize(640, 360); right.addWidget(s.prev, 1)
        bb = QDialogButtonBox(QDialogButtonBox.Ok | QDialogButtonBox.Cancel); bb.accepted.connect(s.accept); bb.rejected.connect(s.reject); right.addWidget(bb)
        s.fill()
    def cur(s): return s.cs.setdefault(s.lang.currentText(), {})
    def set(s, k, v): s.cur()[k] = v; s.show_()
    def fill(s, *_):
        s.base.blockSignals(True); s.base.setCurrentText(s.cur().get('base') or 'one-dark'); s.base.blockSignals(False); s.show_()
    def effective(s):
        """colour now shown for each category (custom or from the base style)."""
        st = make_style(s.cur()); out = {'background': st.background_color}
        for cat, tks in CATS: c = st.style_for_token(tks[0]).get('color'); out[cat] = '#' + c if c else ''
        return out
    def pick(s, cat, reset=False):
        c = s.cur(); cols = c.setdefault('colors', {})
        if reset: c.pop('bg', None) if cat == 'background' else cols.pop(cat, None)
        else:
            q = QColorDialog.getColor(QColor(s.effective()[cat] or '#808080'), s, cat)
            if not q.isValid(): return
            if cat == 'background': c['bg'] = q.name()
            else: cols[cat] = q.name()
        s.show_()
    def copy_all(s):
        for l in LANG: s.cs[l] = copy.deepcopy(s.cur())
    def show_(s):
        c = s.cur(); eff = s.effective()
        for cat, b in s.btn.items():
            col = eff[cat]; custom = bool(c.get('bg')) if cat == 'background' else bool(c.get('colors', {}).get(cat))
            b.setText((col or '(inherits)') + ('  custom' if custom else '  from style'))
            b.setStyleSheet('background:%s;color:%s' % (col, '#000' if QColor(col).lightness() > 128 else '#fff') if col else '')
        d = new_item('code', lang=s.lang.currentText(), code=SAMPLES[s.lang.currentText()], header='preview', ref=s.lang.currentText(), linenos=True, w=1200, h=420, size=30)
        pm = QPixmap(1200, 420); pm.fill(Qt.transparent); p = QPainter(pm); hints(p); paint_item(p, d, cs=s.cs); p.end()
        s.prev.setPixmap(pm.scaled(s.prev.width(), s.prev.height(), Qt.KeepAspectRatio, Qt.SmoothTransformation))

# ---------------------------------------------------------------- properties panel
class Props(QScrollArea):
    def __init__(s, ed):
        super().__init__(); s.ed = ed; s.it = None; s.w = {}; s.lock = False; s.setWidgetResizable(True); s.setMinimumWidth(380)
    def show_for(s, items):
        s.it = items[0] if len(items) == 1 else None; s.w = {}; box = QWidget(); f = QFormLayout(box)
        if not s.it:
            sl = s.ed.slide()
            f.addRow(QLabel('<b>Slide %d / %d</b>' % (s.ed.cur + 1, len(s.ed.deck['slides'])) + ('  (%d items selected)' % len(items) if items else '')))
            f.addRow('background', s.color_btn(sl['background'], s.set_bg))
            tr = QComboBox(); tr.addItems(['fade', 'none']); tr.setCurrentText(sl['transition']); tr.setToolTip('into this slide and between its steps')
            tr.currentTextChanged.connect(lambda x: s.set_slide('transition', x)); f.addRow('transition', tr)
            au = QLineEdit(sl['auto']); au.setToolTip('auto-run (presenter A, --auto): seconds per step, e.g. 4 or 3, 6, 2 (per step, the last repeats)')
            au.textChanged.connect(lambda x: s.set_slide('auto', x)); f.addRow('auto (s)', au)
            nt = QPlainTextEdit(sl['notes']); nt.setMinimumHeight(160); nt.setPlaceholderText('speaker notes / voiceover script (Markdown): presenter N window')
            nt.textChanged.connect(lambda: s.set_slide('notes', nt.toPlainText())); f.addRow('notes', nt)
            f.addRow(QLabel('Insert items from the toolbar, the Insert menu, right click, or drop files (images, code, trace.json, '
                            '.litematic) on the canvas.\nDrag the blue square to resize (Shift: keep aspect / snap the line angle). '
                            'Arrows nudge (Shift x10).\nPresent: F5 (current slide), Shift+F5 (start).', wordWrap=True))
        else:
            d = s.it.d; f.addRow(QLabel('<b>%s</b>' % d['type']))
            for k, kind in COMMON + FIELDS[d['type']]:
                w = s.make(k, kind, d[k]); w.setToolTip(TIPS.get(k, '')); s.w[k] = w; f.addRow(k, w)
            if d['type'] == 'code':
                b = QPushButton('Load from file...'); b.setToolTip('replace the code with lines of a file; header = file name, ref = path:lines')
                b.clicked.connect(lambda: s.ed.code_from_file(item=s.it)); f.addRow(b); b.setText('Pick lines from file...')
                c = QPushButton('%s colours (deck)...' % d['lang'].capitalize()); c.setToolTip('colours of all %s code with theme deck' % d['lang'])
                c.clicked.connect(lambda: s.ed.code_colors(d['lang'])); f.addRow(c)
                b.setToolTip('opens the file of ref (or asks for one) with its lines selected; replaces the code, header, ref, line numbers')
            if d['type'] == 'view3d':
                b = QPushButton('Preview in a window'); b.setToolTip('the viewer at this tick and camera: orbit / zoom there, then Use preview camera')
                b.clicked.connect(lambda: s.ed.preview3d(d)); f.addRow(b)
                b = QPushButton('Use preview camera'); b.setToolTip('the presenter starts this view with the preview window camera (and its Follow machine state)')
                b.clicked.connect(lambda: s.ed.use_camera(d)); c = QPushButton('Clear camera'); c.clicked.connect(lambda: s.set('camera', None) or s.show_for([s.it]))
                c.setEnabled(bool(d['camera'])); row = QHBoxLayout(); row.addWidget(b); row.addWidget(c); f.addRow(row)
                f.addRow(QLabel('camera: ' + ('saved (rotation %.2f %.2f, distance %.1f%s)' % (*d['camera']['rot'], d['camera']['dist'], ', follows the machine' if d['camera']['follow'] else '')
                                              if d['camera'] else 'automatic (whole machine)')))
            if d['type'] == 'image':
                b = QPushButton('Fit box to image aspect'); b.clicked.connect(s.img_aspect); f.addRow(b)
        s.setWidget(box)
    def make(s, k, kind, v):
        if kind == 'int':
            w = QSpinBox(); w.setRange(0 if k in ('step', 'size', 'width', 'radius', 'tick', 'start') else -20000, 20000); w.setValue(v)
            w.valueChanged.connect(lambda x: s.set(k, x)); return w
        if kind == 'float':
            w = QDoubleSpinBox(); w.setRange(0.1, 1000); w.setValue(v); w.valueChanged.connect(lambda x: s.set(k, x)); return w
        if kind == 'bool':
            w = QCheckBox(); w.setChecked(v); w.toggled.connect(lambda x: s.set(k, x)); return w
        if kind == 'color': return s.color_btn(v, lambda c: s.set(k, c))
        if kind.startswith('choice:'):
            w = QComboBox(); w.addItems(kind[7:].split(',')); w.setCurrentText(v); w.currentTextChanged.connect(lambda x: s.set(k, x)); return w
        if kind == 'font':
            w = QFontComboBox(); w.setCurrentFont(QFont(v) if v else QApplication.font()); w.currentFontChanged.connect(lambda f: s.set(k, f.family())); return w
        if kind in ('text', 'code'):
            w = QPlainTextEdit(v); w.setMinimumHeight(320 if kind == 'code' else 120)
            if kind == 'code': w.setFont(mono(13)); w.setLineWrapMode(QPlainTextEdit.NoWrap)
            w.textChanged.connect(lambda: s.set(k, w.toPlainText())); return w
        if kind.startswith('file:'):
            box = QWidget(); h = QHBoxLayout(box); h.setContentsMargins(0, 0, 0, 0); e = QLineEdit(v); b = QPushButton('...'); b.setFixedWidth(30)
            e.editingFinished.connect(lambda: s.set(k, os.path.abspath(e.text()) if e.text() else ''))
            def pick():
                p = QFileDialog.getOpenFileName(s, k, os.path.dirname(e.text()) or s.ed.lastdir(), kind[5:])[0]
                if p: e.setText(p); s.set(k, p); s.ed.setdir(p)
            b.clicked.connect(pick); h.addWidget(e, 1); h.addWidget(b); return box
        w = QLineEdit(v); w.textChanged.connect(lambda x: s.set(k, x)); return w
    def color_btn(s, v, cb):
        b = QPushButton(v)
        def style(c): b.setText(c); b.setStyleSheet('background:%s;color:%s' % (c, '#000' if QColor(c).lightness() > 128 or QColor(c).alpha() < 100 else '#fff'))
        def pick():
            c = QColorDialog.getColor(QColor(b.text()), s, 'colour', QColorDialog.ShowAlphaChannel)
            if c.isValid(): n = c.name(QColor.HexArgb if c.alpha() < 255 else QColor.HexRgb); style(n); cb(n)
        style(v); b.clicked.connect(pick); return b
    def set(s, k, v):
        if s.lock or not s.it: return
        s.it.d[k] = v
        if k == 'start': s.it.d['nums'] = []   # explicit start numbering replaces the picker's file numbers
        s.it.sync(); s.ed.touch()
    def set_slide(s, k, v): s.ed.slide()[k] = v; s.ed.touch()
    def set_bg(s, c): s.ed.slide()['background'] = c; s.ed.page.setBrush(QColor(c)); s.ed.touch()
    def img_aspect(s):
        pm = pixmap(s.it.d['path'])
        if pm and not pm.isNull(): s.it.d['h'] = round(s.it.d['w'] * pm.height() / pm.width()); s.it.sync(); s.refresh(); s.ed.touch()
    def refresh(s):
        """geometry fields follow mouse drags."""
        if not s.it: return
        s.lock = True
        for k in ('x', 'y', 'w', 'h'): s.w[k].setValue(s.it.d[k])
        s.lock = False

# ---------------------------------------------------------------- editor window
class Editor(QMainWindow):
    def __init__(s, path=None):
        super().__init__(); s.path = None; s.cur = 0; s.clip = []; s.clip_from = None; s.at = None; s.pres = None; s._prev = None; s._prev_id = None
        s.scene = QGraphicsScene(-60, -60, W + 120, H + 120, s); s.scene.setBackgroundBrush(QColor('#5a5a60'))
        s.scene.selectionChanged.connect(lambda: shiboken6.isValid(s.scene) and s.props.show_for(s.selected()))   # also fires while Qt tears down
        s.view = Canvas(s); s.props = Props(s)
        s.list = QListWidget(); s.list.setIconSize(QSize(192, 108)); s.list.setFixedWidth(232); s.list.setDragDropMode(QAbstractItemView.InternalMove)
        s.list.currentRowChanged.connect(lambda i: i >= 0 and i != s.cur and s.show_slide(i)); s.list.model().rowsMoved.connect(s.reordered)
        sp = QSplitter(); sp.addWidget(s.list); sp.addWidget(s.view); sp.addWidget(s.props); sp.setStretchFactor(1, 1); sp.setSizes([232, 1000, 400]); s.setCentralWidget(sp)
        s.timer = QTimer(s); s.timer.setSingleShot(True); s.timer.setInterval(400); s.timer.timeout.connect(s.commit)
        s.menus(); s.resize(1600, 900)
        if path: s.open(path)
        else: s.reset(new_deck(), None)

    # -- actions and menus
    def act(s, menu, name, fn, key=None, tb=None):
        a = QAction(name, s); a.triggered.connect(lambda *_: fn())
        if key: a.setShortcut(QKeySequence(key))
        menu.addAction(a)
        if tb is not None: tb.addAction(a)
        return a
    def menus(s):
        mb = s.menuBar(); tb = QToolBar('Insert'); s.addToolBar(tb)
        m = mb.addMenu('&File')
        s.act(m, 'New', s.new, QKeySequence.New); s.act(m, 'Open...', s.open, QKeySequence.Open)
        s.act(m, 'Save', s.save, QKeySequence.Save); s.act(m, 'Save as...', s.save_as, QKeySequence.SaveAs); m.addSeparator(); s.act(m, 'Quit', s.close, 'Ctrl+Q')
        m = mb.addMenu('&Edit')
        s.act(m, 'Undo', s.do_undo, QKeySequence.Undo); s.act(m, 'Redo', s.do_redo, QKeySequence.Redo); m.addSeparator()
        s.act(m, 'Copy', s.copy, QKeySequence.Copy); s.act(m, 'Paste', s.paste, QKeySequence.Paste); s.act(m, 'Duplicate', s.duplicate, 'Ctrl+D')
        s.act(m, 'Delete', s.delete); s.act(m, 'Select all', lambda: [i.setSelected(True) for i in s.scene.items() if isinstance(i, SItem)], QKeySequence.SelectAll)
        m.addSeparator(); s.act(m, 'Bring to front', lambda: s.zorder(1), 'Ctrl+]'); s.act(m, 'Send to back', lambda: s.zorder(-1), 'Ctrl+[')
        m.addSeparator(); s.act(m, 'Code colours...', s.code_colors)
        s.ins = m = mb.addMenu('&Insert')
        for t, name in (('text', 'Text'), ('rect', 'Rectangle'), ('ellipse', 'Ellipse'), ('line', 'Line'), ('arrow', 'Arrow')):
            s.act(m, name, lambda t=t: s.add(t), tb=tb)
        tb.addSeparator(); m.addSeparator()
        for lang, name in (('java', 'Java'), ('lean', 'Lean'), ('c', 'C'), ('python', 'Python')):
            s.act(m, name + ' code', lambda lang=lang: s.add('code', lang=lang), tb=tb)
        s.act(m, 'Code from file...', s.code_from_file, tb=tb); tb.addSeparator(); m.addSeparator()
        s.act(m, 'Image...', lambda: s.pick_add(FIELDS['image'][0][1][5:]), tb=tb)
        s.act(m, 'LaTeX', lambda: s.add('latex'), tb=tb)
        s.act(m, '3D view...', lambda: s.pick_add('Trace or schematic (*.json *.litematic)', os.path.join(TESTING, 'cases')), tb=tb)
        m.addSeparator(); s.act(m, 'Zoom area', lambda: s.add('zoom', step=s.next_step()))
        s.act(m, 'Zoom on selection', s.zoom_selection, 'Ctrl+Alt+Z', tb=tb)
        m = mb.addMenu('&Slide')
        s.act(m, 'New slide', s.add_slide, 'Ctrl+M'); s.act(m, 'Duplicate slide', s.dup_slide, 'Ctrl+Shift+D'); s.act(m, 'Delete slide', s.del_slide)
        s.act(m, 'Move slide up', lambda: s.move_slide(-1), 'Ctrl+Shift+Up'); s.act(m, 'Move slide down', lambda: s.move_slide(1), 'Ctrl+Shift+Down')
        s.act(m, 'Previous slide', lambda: s.goto(s.cur - 1), 'PgUp'); s.act(m, 'Next slide', lambda: s.goto(s.cur + 1), 'PgDown')
        m = mb.addMenu('&Present'); tb.addSeparator()
        s.act(m, 'From current slide', lambda: s.present(s.cur), 'F5', tb=tb); s.act(m, 'From start', lambda: s.present(0), 'Shift+F5')
        s.act(m, 'Recording audio source...', s.pick_audio)
        m.addSeparator(); m.addAction(Presenter.__doc__.strip()).setEnabled(False)
    def ctx_menu(s):
        m = QMenu(s)
        if s.selected():
            for n, f in (('Copy', s.copy), ('Duplicate', s.duplicate), ('Delete', s.delete), ('Bring to front', lambda: s.zorder(1)), ('Send to back', lambda: s.zorder(-1))):
                m.addAction(n, f)
            m.addSeparator()
        if s.clip: m.addAction('Paste', s.paste)
        m.addMenu(s.ins); return m

    # -- state, undo
    def slide(s): return s.deck['slides'][s.cur]
    def selected(s): return [i for i in s.scene.selectedItems() if isinstance(i, SItem)]
    def dump(s): return json.dumps(s.deck, sort_keys=True)
    def reset(s, deck, path):
        s.deck = deck; s.path = path; s.cur = 0; s.undo = [s.dump()]; s.redo = []; s.saved = s.undo[0]; s.refresh_list(); s.show_slide(0)
    def touch(s): s.timer.start()
    def item_changed(s, it): s.props.refresh() if s.props.it is it else None; s.touch()
    def commit(s):
        s.timer.stop(); cur = s.dump()
        if cur != s.undo[-1]:
            s.undo.append(cur); s.undo = s.undo[-300:]; s.redo = []
            it = s.list.item(s.cur)
            if it: it.setIcon(thumb(s.slide(), s.deck['code_styles']))
        s.title()
    def restore(s, js):
        sel = {i.d['id'] for i in s.selected()}; s.deck = json.loads(js); s.cur = min(s.cur, len(s.deck['slides']) - 1)
        s.refresh_list(); s.show_slide(s.cur, sel); s.title()
    def do_undo(s):
        s.commit()
        if len(s.undo) > 1: s.redo.append(s.undo.pop()); s.restore(s.undo[-1])
    def do_redo(s):
        if s.redo: s.undo.append(s.redo.pop()); s.restore(s.undo[-1])
    def dirty(s): return s.dump() != s.saved
    def title(s): s.setWindowTitle('UM slides - %s%s' % (s.path or 'untitled', ' *' if s.dirty() else ''))

    # -- slides
    def refresh_list(s):
        s.list.blockSignals(True); s.list.clear()
        for i, sl in enumerate(s.deck['slides']):
            it = QListWidgetItem(thumb(sl, s.deck['code_styles']), str(i + 1)); it.setData(Qt.UserRole, i); s.list.addItem(it)
        s.list.setCurrentRow(s.cur); s.list.blockSignals(False)
    def show_slide(s, i, select=()):
        s.cur = i; s.scene.blockSignals(True); s.scene.clear(); s.scene.blockSignals(False)
        s.page = QGraphicsRectItem(0, 0, W, H); s.page.setBrush(QColor(s.slide()['background'])); s.page.setPen(Qt.NoPen); s.page.setZValue(-1e6); s.scene.addItem(s.page)
        for z, d in enumerate(s.slide()['items']):
            it = SItem(d, s); it.setZValue(z); s.scene.addItem(it); it.setSelected(d['id'] in select)
        s.list.blockSignals(True); s.list.setCurrentRow(i); s.list.blockSignals(False); s.props.show_for(s.selected())
    def goto(s, i):
        if 0 <= i < len(s.deck['slides']): s.commit(); s.show_slide(i)
    def slides_changed(s, i): s.cur = i; s.refresh_list(); s.show_slide(i); s.touch()
    def add_slide(s): s.deck['slides'].insert(s.cur + 1, new_slide(s.slide()['background'])); s.slides_changed(s.cur + 1)
    def dup_slide(s):
        sl = copy.deepcopy(s.slide())
        for d in sl['items']: d['id'] = uuid.uuid4().hex
        s.deck['slides'].insert(s.cur + 1, sl); s.slides_changed(s.cur + 1)
    def del_slide(s):
        if len(s.deck['slides']) > 1: s.deck['slides'].pop(s.cur); s.slides_changed(min(s.cur, len(s.deck['slides']) - 1))
    def move_slide(s, d):
        j = s.cur + d; L = s.deck['slides']
        if 0 <= j < len(L): L[s.cur], L[j] = L[j], L[s.cur]; s.slides_changed(j)
    def reordered(s, *_):
        old = s.deck['slides']; order = [s.list.item(r).data(Qt.UserRole) for r in range(s.list.count())]
        s.deck['slides'] = [old[i] for i in order]; QTimer.singleShot(0, lambda: s.slides_changed(s.list.currentRow()))

    # -- items
    def add(s, t, **kw):
        d = new_item(t, **kw); c = s.at or QPointF(W / 2, H / 2)
        d['x'], d['y'] = round(c.x() - (d['w'] / 2 if t not in LINES else 0)), round(c.y() - (d['h'] / 2 if t not in LINES else 0))
        s.slide()['items'].append(d); s.show_slide(s.cur, {d['id']}); s.touch(); return d
    def add_file(s, p):
        e = os.path.splitext(p)[1].lower(); s.setdir(p)
        if e in IMG:
            pm = pixmap(p); w = min(1200, pm.width()) if pm and not pm.isNull() else 800
            s.add('image', path=p, w=w, h=round(w * pm.height() / pm.width()) if pm and not pm.isNull() else 450)
        elif e in ('.json', '.litematic'): s.add('view3d', path=p)
        elif e in EXT: s.code_from_file(p)
        else: QMessageBox.information(s, 'Insert', 'unknown file type: ' + p)
    def pick_add(s, filt, d=None):
        p = QFileDialog.getOpenFileName(s, 'Insert', d or s.lastdir(), filt)[0]
        if p: s.add_file(p)
    def code_from_file(s, p=None, item=None):
        """pick lines of a file (LinePicker) -> code item: lang from the extension, header = file name, ref = repo path:lines,
        line numbers = file lines. For an existing item, opens the file of its ref with the same lines selected."""
        pre = set()
        if not p and item and item.d['ref']:
            f, _, rg = item.d['ref'].rpartition(':') if ':' in item.d['ref'] else (item.d['ref'], '', '')
            f = f if os.path.isabs(f) else os.path.join(REPO, f)
            if os.path.isfile(f):
                p = f
                try: pre = parse_lines(rg)
                except ValueError: pre = set()
        while True:
            p = p or QFileDialog.getOpenFileName(s, 'Code from file', s.lastdir(), 'Code (*.java *.lean *.c *.h *.py);;All files (*)')[0]
            if not p: return
            s.setdir(p); dlg = LinePicker(s, p, pre)
            if dlg.exec(): break
            if not dlg.other: return
            p, pre = None, set()
        ns = dlg.picked(); whole = not ns; ns = ns or list(range(1, len(dlg.L) + 1)); lang = EXT.get(os.path.splitext(p)[1].lower(), 'python')
        code, nums = excerpt(dlg.L, ns, lang, dlg.dedent.isChecked())
        rel = os.path.relpath(p, REPO) if os.path.abspath(p).startswith(REPO + os.sep) else p
        kw = dict(code=code, nums=nums, lang=lang, header=os.path.basename(p), ref=rel + ('' if whole else ':' + ranges(ns)), start=ns[0], linenos=not whole)
        if item: item.d.update(kw); item.sync(); s.props.show_for([item]); s.touch()
        else: s.add('code', **kw)
    def next_step(s): return max((item_steps(d) for d in s.slide()['items']), default=0) + 1
    def zoom_selection(s):
        """zoom item over the selected items (margin 5 %), at the step after the slide's last one."""
        its = [i for i in s.selected() if i.d['type'] != 'zoom']
        if not its: return QMessageBox.information(s, 'Zoom', 'Select the items to zoom on first.')
        box = lambda d: QRectF(min(d['x'], d['x'] + d['w']), min(d['y'], d['y'] + d['h']), abs(d['w']), abs(d['h']))
        r = box(its[0].d)
        for i in its[1:]: r = r.united(box(i.d))
        m = .05 * max(r.width(), r.height()); r = r.adjusted(-m, -m, m, m)
        s.at = r.center(); s.add('zoom', w=round(r.width()), h=round(r.height()), step=s.next_step()); s.at = None
    def pick_audio(s):
        src = audio_sources()
        if not src: return QMessageBox.information(s, 'Audio', 'no PulseAudio / PipeWire source found (pactl)')
        cur = QSettings('um', 'slides').value('audio', ''); items = ['(none: video only)'] + src
        v, ok = QInputDialog.getItem(s, 'Recording audio source', 'Presenter Shift+F9 records with this source (a microphone;\n'
                                     '"...monitor" sources record the computer sound):', items, items.index(cur) if cur in items else 0, False)
        if ok: QSettings('um', 'slides').setValue('audio', '' if v == items[0] else v)
    def code_colors(s, lang=None):
        dlg = CodeColors(s, s.deck['code_styles'], lang or next((i.d['lang'] for i in s.selected() if i.d['type'] == 'code'), 'lean'))
        if dlg.exec():
            sel = {i.d['id'] for i in s.selected()}; s.deck['code_styles'] = dlg.cs; s.refresh_list(); s.show_slide(s.cur, sel); s.touch()
    def preview3d(s, d):
        if not HAS3D or not os.path.exists(d['path']): return QMessageBox.information(s, '3D view', '3D viewer unavailable or file missing')
        s._prev = view3d.Viewer3D(d['path']); s._prev.go(d['tick'], None); s._prev_id = d['id']
        if d['camera']: s._prev.set_camera(d['camera'])
        s._prev.show()
    def use_camera(s, d):
        if not (s._prev and shiboken6.isValid(s._prev) and s._prev.isVisible() and s._prev_id == d['id']):
            return QMessageBox.information(s, 'Camera', 'Open "Preview in a window" for this 3D view first, set the camera there, then press this again.')
        def got(cam): d['camera'] = cam; s.show_slide(s.cur, {d['id']}); s.touch()
        s._prev.get_camera(got)
    def copy(s): s.clip = [copy.deepcopy(i.d) for i in s.selected()]; s.clip_from = s.cur
    def paste(s, off=None):
        if not s.clip: return
        off = (20 if s.clip_from == s.cur else 0) if off is None else off; ids = set()
        for d in s.clip:
            n = copy.deepcopy(d); n['id'] = uuid.uuid4().hex; n['x'] += off; n['y'] += off; s.slide()['items'].append(n); ids.add(n['id'])
        s.show_slide(s.cur, ids); s.touch()
    def duplicate(s): s.copy(); s.paste(20)
    def delete(s):
        ids = {i.d['id'] for i in s.selected()}
        if ids: s.slide()['items'] = [d for d in s.slide()['items'] if d['id'] not in ids]; s.show_slide(s.cur); s.touch()
    def zorder(s, d):
        ids = {i.d['id'] for i in s.selected()}; its = s.slide()['items']; a = [x for x in its if x['id'] in ids]; b = [x for x in its if x['id'] not in ids]
        s.slide()['items'] = b + a if d > 0 else a + b; s.show_slide(s.cur, ids); s.touch()

    # -- files
    def lastdir(s): return QSettings('um', 'slides').value('dir', REPO)
    def setdir(s, p): QSettings('um', 'slides').setValue('dir', os.path.dirname(os.path.abspath(p)))
    def ask_save(s):
        s.commit()
        if not s.dirty(): return True
        r = QMessageBox.question(s, 'Unsaved changes', 'Save the deck first?', QMessageBox.Save | QMessageBox.Discard | QMessageBox.Cancel)
        return r == QMessageBox.Discard or (r == QMessageBox.Save and s.save())
    def new(s):
        if s.ask_save(): s.reset(new_deck(), None); s.title()
    def open(s, p=None):
        if not p:
            if not s.ask_save(): return
            p = QFileDialog.getOpenFileName(s, 'Open deck', s.lastdir(), 'Slides (*.json)')[0]
            if not p: return
        try: deck = read_deck(p)
        except Exception as e: return QMessageBox.warning(s, 'Open', '%s\n%s' % (p, e))
        s.setdir(p); s.reset(deck, os.path.abspath(p)); s.title()
    def save(s):
        if not s.path: return s.save_as()
        s.commit(); write_deck(s.path, s.deck); s.saved = s.dump(); s.title(); return True
    def save_as(s):
        p = QFileDialog.getSaveFileName(s, 'Save deck', s.path or s.lastdir(), 'Slides (*.json)')[0]
        if not p: return False
        if not p.endswith('.json'): p += '.json'
        s.path = os.path.abspath(p); s.setdir(p); return s.save()
    def closeEvent(s, e): e.accept() if s.ask_save() else e.ignore()

    def present(s, i):
        s.commit(); s.pres = Presenter(copy.deepcopy(s.deck), i, s.path); s.pres.closed.connect(s.goto); s.pres.showFullScreen()

def main():
    ap = argparse.ArgumentParser(description='UM slides editor / presenter')
    ap.add_argument('deck', nargs='?'); ap.add_argument('--present', nargs='?', const=1, type=int, metavar='N', help='present from slide N (1-based)')
    ap.add_argument('--auto', action='store_true', help='with --present: auto-run (slide auto seconds per step)')
    ap.add_argument('--record', nargs='?', const='', metavar='OUT.mp4', help='with --present: hands-free recording: auto-run from slide N to the '
                    'end into OUT.mp4 (default: recordings/ next to the deck), then quit')
    ap.add_argument('--audio', metavar='SOURCE', help='with --record: PulseAudio source to record too (see pactl list short sources)')
    a = ap.parse_args()
    app = QApplication(sys.argv[:1]); app.setApplicationName('UM slides')
    if a.present is not None or a.record is not None:
        if not a.deck: ap.error('--present / --record need a deck')
        w = Presenter(read_deck(a.deck), (a.present or 1) - 1, os.path.abspath(a.deck)); w.showFullScreen()
        if a.record is not None:
            out = a.record or os.path.join(os.path.dirname(os.path.abspath(a.deck)), 'recordings',
                                           os.path.splitext(os.path.basename(a.deck))[0] + time.strftime('_%Y%m%d_%H%M%S.mp4'))
            def start(): w.start_rec(out, a.audio); w.quit_at_end = True; w.toggle_auto()   # after the 3D views loaded
            QTimer.singleShot(2500, start)
        elif a.auto: QTimer.singleShot(1000, w.toggle_auto)
    else: w = Editor(a.deck); w.show()
    sys.exit(app.exec())

if __name__ == '__main__': main()
