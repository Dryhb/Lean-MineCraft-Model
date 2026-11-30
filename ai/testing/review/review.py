#!/usr/bin/env python3
"""Proof review deck (PySide6). Run: testing/.venv/bin/python testing/review/review.py

One card per Lean theorem of lean/UM/ModelFacts*.lean (data/cards.json, built by extract.py).
Answers: Approve / Flag (comes back at the end of the deck) / Refute. Saved at once, one file per answer type:
progress/approved.json, progress/flagged.json, progress/refuted.json  ({lean name: {time, note, folder, file}}).
progress/session.json keeps the deck (folders, mode, current card) so a closed session resumes where it stopped.
review/folders.json lists extra Lean folders (button 'Add Lean folder...'); extract.py reads them.
Left panel: the definitions used by the current card (from the shared table data/defs.json).
"""
import os, sys, json, re, time, html, tempfile, subprocess
HERE = os.path.dirname(os.path.abspath(__file__)); TESTING = os.path.dirname(HERE)
DATA = os.path.join(HERE, 'data'); PROG = os.path.join(HERE, 'progress'); FOLDERS = os.path.join(HERE, 'folders.json')
sys.path.insert(0, TESTING); sys.path.insert(0, os.path.join(TESTING, 'tools'))
from PySide6.QtCore import Qt, QSettings, QTimer, QEvent
from PySide6.QtGui import QColor, QFont, QFontDatabase, QKeySequence, QShortcut, QSyntaxHighlighter, QTextCharFormat, QTextCursor, QPalette, QAction
from PySide6.QtWidgets import (QApplication, QMainWindow, QWidget, QVBoxLayout, QHBoxLayout, QPushButton, QLabel, QPlainTextEdit,
    QLineEdit, QComboBox, QSplitter, QScrollArea, QFrame, QToolButton, QMenu, QCheckBox, QProgressBar, QMessageBox, QSizePolicy, QToolTip, QFileDialog)

STATUSES = ('approved', 'flagged', 'refuted')
COLORS = {'approved': '#2e9e5b', 'flagged': '#d99a1e', 'refuted': '#d64545', None: '#8a8f98'}
LABEL = {'approved': 'Approved', 'flagged': 'Flagged', 'refuted': 'Refuted', None: 'Not reviewed'}
MODES = [('deck', 'Review deck (unreviewed, then flagged)'), ('flagged', 'Flagged only'), ('refuted', 'Refuted only'), ('all', 'Browse all')]


def jload(path, default):
    try:
        with open(path, encoding='utf-8') as f: return json.load(f)
    except (OSError, ValueError):
        return default


def jsave(path, obj):
    """Atomic write: a crash never leaves a half-written answer file."""
    os.makedirs(os.path.dirname(path), exist_ok=True)
    fd, tmp = tempfile.mkstemp(dir=os.path.dirname(path), suffix='.tmp')
    with os.fdopen(fd, 'w', encoding='utf-8') as f: json.dump(obj, f, indent=1, ensure_ascii=False)
    os.replace(tmp, path)


class Store:
    """The three answer files. A card id is in at most one of them."""
    def __init__(s):
        s.d = {k: jload(os.path.join(PROG, k + '.json'), {}) for k in STATUSES}
    def __init__(s, hashes=None):
        s.d = {k: jload(os.path.join(PROG, k + '.json'), {}) for k in STATUSES}
        s.h = hashes or {}      # current text hash of every card: an answer given to another text is stale
    def raw(s, cid):
        for k in STATUSES:
            if cid in s.d[k]: return k, s.d[k][cid]
        return None, None
    def stale(s, cid):
        st, e = s.raw(cid)
        return bool(st and e.get('hash') and s.h.get(cid) and e['hash'] != s.h[cid])
    def status(s, cid):
        """Answer of the card, None if unanswered or if the theorem changed since it was answered."""
        st, e = s.raw(cid)
        return None if s.stale(cid) else st
    def entry(s, cid):
        st = s.status(cid); return st, (s.raw(cid)[1] if st else None)
    def put(s, card, st, note):
        old = s.raw(card['id'])
        for k in STATUSES: s.d[k].pop(card['id'], None)
        if st: s.d[st][card['id']] = {'time': time.strftime('%Y-%m-%d %H:%M:%S'), 'seq': time.time(), 'note': note,
                                       'folder': card['folder'], 'file': '%s:%d' % (card['file'], card['line']),
                                       'hash': card.get('hash', '')}
        s.save(); return old
    def restore(s, cid, old):
        for k in STATUSES: s.d[k].pop(cid, None)
        if old[0]: s.d[old[0]][cid] = old[1]
        s.save()
    def save(s):
        for k in STATUSES: jsave(os.path.join(PROG, k + '.json'), s.d[k])


# ---------------------------------------------------------------- Lean text

KW = r'\b(theorem|lemma|def|by|fun|let|have|show|from|at|with|match|if|then|else|do|in|exact|refine|intro|intros|rw|simp|simp_all|omega|decide|cases|rcases|obtain|rfl|calc|induction|exfalso|apply|generalize|dsimp|unfold|constructor|exists|use|by_cases|split|repeat|first|all_goals|trivial|subst|congr|ext|specialize|rename_i|nofun|sorry)\b'


class LeanHL(QSyntaxHighlighter):
    def __init__(s, doc, dark):
        super().__init__(doc)
        def f(c, bold=False, it=False):
            x = QTextCharFormat(); x.setForeground(QColor(c)); x.setFontWeight(QFont.Bold if bold else QFont.Normal); x.setFontItalic(it); return x
        s.rules = [(re.compile(KW), f('#c678dd' if dark else '#8b2fc9', True)),
                   (re.compile(r'(?<![\w.])\.[a-z][A-Za-z0-9_]*'), f('#56b6c2' if dark else '#0b7a8a')),
                   (re.compile(r'\b\d+\b'), f('#d19a66' if dark else '#b0560b')),
                   (re.compile(r'[∀∃→↔∧∨¬≤≥≠⟨⟩←▸·]'), f('#e5c07b' if dark else '#a05a00', True)),
                   (re.compile(r'--[^\n]*'), f('#7f848e' if dark else '#7a7f87', it=True))]
        s.doc_fmt = f('#7f848e' if dark else '#6a737d', it=True)
    def highlightBlock(s, text):
        for rx, fm in s.rules:
            for m in rx.finditer(text): s.setFormat(m.start(), m.end() - m.start(), fm)
        # block comments / docstrings across lines
        start = 0 if s.previousBlockState() == 1 else -1
        i = 0; s.setCurrentBlockState(0)
        while True:
            if start < 0:
                j = text.find('/-', i)
                if j < 0: break
                start = j
            k = text.find('-/', max(start, i) + (2 if start == i and s.previousBlockState() != 1 else 0))
            if k < 0:
                s.setFormat(start, len(text) - start, s.doc_fmt); s.setCurrentBlockState(1); break
            s.setFormat(start, k + 2 - start, s.doc_fmt); i = k + 2; start = -1


def mono():
    f = QFontDatabase.systemFont(QFontDatabase.FixedFont); f.setPointSize(10); return f


class Code(QPlainTextEdit):
    """Read-only Lean text, auto height, hover = plain-English meaning, click = show the definition on the left."""
    def __init__(s, owner, dark):
        super().__init__(); s.owner = owner
        s.setReadOnly(True); s.setFont(mono()); s.setLineWrapMode(QPlainTextEdit.NoWrap)
        s.setVerticalScrollBarPolicy(Qt.ScrollBarAlwaysOff); s.setSizePolicy(QSizePolicy.Expanding, QSizePolicy.Fixed)
        s.hl = LeanHL(s.document(), dark); s.setMouseTracking(True); s.viewport().setMouseTracking(True)
        s.viewport().installEventFilter(s); s.setObjectName('code')
    def set(s, text):
        s.setPlainText(text)
        n = max(1, text.count('\n') + 1)
        s.setFixedHeight(int(n * s.fontMetrics().lineSpacing() + 16 + (s.horizontalScrollBar().sizeHint().height() if max(map(len, text.split('\n'))) > 110 else 0)))
    def word_at(s, pos):
        c = s.cursorForPosition(pos); b = c.block().text(); i = c.positionInBlock()
        for m in re.finditer(r"[A-Za-z_][A-Za-z0-9_'!?]*", b):
            if m.start() <= i <= m.end(): return m.group(0)
        return None
    def eventFilter(s, obj, ev):
        if ev.type() == QEvent.ToolTip:
            w = s.word_at(ev.pos()); k = s.owner.tok(w)
            if k:
                d = s.owner.defs.get(k, {})
                QToolTip.showText(ev.globalPos(), '<b>%s</b><br>%s' % (esc(k), esc(d.get('en') or d.get('doc') or d.get('sig', ''))[:600]), s)
            else: QToolTip.hideText()
            return True
        if ev.type() == QEvent.MouseButtonRelease and ev.button() == Qt.LeftButton and not s.textCursor().hasSelection():
            k = s.owner.tok(s.word_at(ev.position().toPoint()))
            if k: s.owner.focus_def(k)
        return False


def esc(t):
    return html.escape(t, quote=False)    # Qt rich text does not decode &#x27;


def rich(doc):
    """Docstring -> HTML: `code` spans in monospace."""
    t = esc(doc)
    return re.sub(r'`([^`]+)`', r'<code style="background:rgba(127,127,127,.15);padding:0 3px;border-radius:3px">\1</code>', t)


# ---------------------------------------------------------------- definition cards (left)

class DefCard(QFrame):
    def __init__(s, k, d, owner=None):
        super().__init__(); s.setObjectName('def'); s.key = k; s.owner = owner
        v = QVBoxLayout(s); v.setContentsMargins(10, 8, 10, 8); v.setSpacing(4)
        h = QHBoxLayout(); t = QLabel('<b>%s</b>' % esc(k.replace('UM.', '', 1) if k.startswith('UM.') else k))
        t.setTextInteractionFlags(Qt.TextSelectableByMouse); t.setWordWrap(True); h.addWidget(t, 1)
        kd = QLabel(d['kind']); kd.setObjectName('kind'); h.addWidget(kd, 0, Qt.AlignTop); v.addLayout(h)
        txt = d['en'] or d['doc']
        if txt:
            e = QLabel(rich(txt)); e.setWordWrap(True); e.setTextInteractionFlags(Qt.TextSelectableByMouse); v.addWidget(e)
        if d['en'] and d['doc'] and d['doc'] != d['en']:
            g = QLabel('<i>Lean doc:</i> ' + rich(d['doc'])); g.setObjectName('dim'); g.setWordWrap(True); v.addWidget(g)
        if d['sig'] and d['kind'] != 'concept':
            sg = QLabel(d['sig']); sg.setTextFormat(Qt.PlainText); sg.setFont(mono()); sg.setObjectName('sig'); sg.setTextInteractionFlags(Qt.TextSelectableByMouse)
            sg.setWordWrap(True); v.addWidget(sg)
        if d['source'] and d['source'].strip() != d['sig'].strip() and d['kind'] not in ('ctor', 'field', 'concept'):
            b = QToolButton(); b.setText('source  %s:%d' % (d['file'], d['line'])); b.setCheckable(True); b.setArrowType(Qt.RightArrow)
            b.setToolButtonStyle(Qt.ToolButtonTextBesideIcon); b.setObjectName('link'); v.addWidget(b)
            src = QLabel(d['source']); src.setTextFormat(Qt.PlainText); src.setFont(mono()); src.setObjectName('sig'); src.setTextInteractionFlags(Qt.TextSelectableByMouse)
            src.hide(); v.addWidget(src)
            b.toggled.connect(lambda on: (src.setVisible(on), b.setArrowType(Qt.DownArrow if on else Qt.RightArrow)))
        elif d['file']:
            f = QLabel('%s:%d' % (d['file'], d['line'])); f.setObjectName('dim'); v.addWidget(f)
        if owner is not None and d['sig'] and d['kind'] != 'concept':     # a Lean statement: right-click menu
            s.setToolTip('right-click: show it in full in the main column'); s.installEventFilter(s)
            for w in s.findChildren(QWidget): w.installEventFilter(s)
    def eventFilter(s, obj, ev):
        if ev.type() == QEvent.ContextMenu:
            m = QMenu(s); a = QAction('Bring to main column', m); a.triggered.connect(lambda: s.owner.park(s.key)); m.addAction(a)
            m.exec(ev.globalPos()); return True
        return super().eventFilter(obj, ev)
    def flash(s, on):
        s.setProperty('hot', on); s.style().unpolish(s); s.style().polish(s)


# ---------------------------------------------------------------- simulation preview

class SimBox(QFrame):
    def __init__(s):
        super().__init__(); s.setObjectName('card'); v = QVBoxLayout(s); v.setContentsMargins(12, 10, 12, 12)
        h = QHBoxLayout(); t = QLabel('<b>Simulator</b>'); h.addWidget(t)
        s.combo = QComboBox(); s.combo.currentIndexChanged.connect(s.pick); h.addWidget(s.combo, 1)
        s.ext = QPushButton('Open in window'); s.ext.setToolTip('open this simulation in the full 3D viewer'); s.ext.clicked.connect(s.open_ext); h.addWidget(s.ext)
        v.addLayout(h)
        s.note = QLabel(); s.note.setWordWrap(True); s.note.setObjectName('dim'); v.addWidget(s.note)
        s.view = None; s.sims = []
        try:
            from render3d import view3d
            if view3d.available():
                s.view = view3d.Viewer3D(frames=[{'t': 0, 'label': '', 'blocks': [], 'log': []}], title='review')
                s.view.setWindowFlags(Qt.Widget); s.view.setMinimumHeight(150); s.view.setMinimumWidth(200)
                s.view.setSizePolicy(QSizePolicy.Ignored, QSizePolicy.Preferred); v.addWidget(s.view)
        except Exception as e:     # no QtWebEngine: text fallback + external matplotlib viewer
            print('3D viewer unavailable:', e)
        if s.view is None:
            s.txt = QPlainTextEdit(); s.txt.setReadOnly(True); s.txt.setFont(mono()); s.txt.setFixedHeight(220); v.addWidget(s.txt)
    def frames(s, sim):
        return [{'t': f['t'], 'label': ('OOS: ' + f['oos']) if f.get('oos') else '%s  ·  tick %d' % (sim['label'], f['t']),
                 'blocks': f['blocks'], 'log': f.get('log', [])} for f in sim['frames']]
    def set(s, sims):
        s.sims = sims; s.combo.blockSignals(True); s.combo.clear()
        for x in sims:
            s.combo.addItem(('[illustration] ' if x['how'] == 'illus' else '') + x['label'] + '   (%d ticks)' % (len(x['frames']) - 1))
        s.combo.blockSignals(False); s.pick(0)
    def pick(s, i):
        if not s.sims or i < 0: return
        x = s.sims[i]
        s.note.setText(('Used in the proof.' if x['how'] == 'proof' else
                        'Illustration: not used by the proof, a run of the simulator showing the behaviour the theorem is about.')
                       + ('  ' + x['note'] if x.get('note') else '') + '  Tick 0 = after the setup actions; arrows / timeline step the ticks.')
        if s.view: s.view.set_frames(s.frames(x)); s.view.go(len(x['frames']) - 1, None)
        else:
            s.txt.setPlainText('\n\n'.join('tick %d%s\n' % (f['t'], ' OOS ' + f['oos'] if f['oos'] else '') +
                                           '\n'.join('  %d %d %d  %s' % tuple(b) for b in sorted(f['blocks'])) for f in x['frames']))
    def open_ext(s):
        if not s.sims: return
        x = s.sims[s.combo.currentIndex()]
        tmp = os.path.join(tempfile.gettempdir(), 'um_review_trace.json')
        jsave(tmp, {'run': x['label'], 'match_ticks': [], 'ticks': [dict(f, log=f.get('log', [])) for f in x['frames']]})
        tool = os.path.join(TESTING, 'render3d', 'view3d.py') if s.view else os.path.join(TESTING, 'viewer.py')
        subprocess.Popen([sys.executable, tool, tmp])


# ---------------------------------------------------------------- main window

class Win(QMainWindow):
    def __init__(s):
        super().__init__()
        s.setWindowTitle('UM proof review')
        s.cards = jload(os.path.join(DATA, 'cards.json'), [])
        s.defs = jload(os.path.join(DATA, 'defs.json'), {})
        sims = jload(os.path.join(DATA, 'sims.json'), {})
        if not s.cards:
            QMessageBox.critical(None, 'No data', 'data/cards.json missing: run  python3 testing/review/extract.py --sim'); sys.exit(1)
        s.by = {c['id']: c for c in s.cards}
        s.simsof = {}
        for k, x in sims.items():
            for c in x.get('cards', []): s.simsof.setdefault(c, []).append(dict(x, how='proof'))
            for c in x.get('illustrates', []): s.simsof.setdefault(c, []).append(dict(x, how='illus'))
        s.folders = list(dict.fromkeys(c['folder'] for c in s.cards))
        s.store = Store({c['id']: c.get('hash') for c in s.cards}); s.sess = jload(os.path.join(PROG, 'session.json'), {})
        s.sel = set(s.sess.get('folders') or [f for f in s.folders if not f.endswith('helpers')])
        s.mode = s.sess.get('mode', 'deck'); s.cur = None; s.undo = []; s.seen = set(); s.def_widgets = {}; s.parked = None
        dark = QApplication.palette().color(QPalette.Window).lightness() < 128
        s.dark = dark
        s.build(); s.style_(dark)
        s.go(s.sess.get('current'))

    # ---- layout
    def build(s):
        root = QWidget(); s.setCentralWidget(root); V = QVBoxLayout(root); V.setContentsMargins(10, 8, 10, 8)
        bar = QHBoxLayout(); V.addLayout(bar)
        s.fbtn = QToolButton(); s.fbtn.setText('Folders'); s.fbtn.setPopupMode(QToolButton.InstantPopup); s.fmenu = QMenu(s); s.fbtn.setMenu(s.fmenu)
        s.fmenu.aboutToShow.connect(s.fill_menu); bar.addWidget(s.fbtn)
        addf = QPushButton('Add Lean folder...'); addf.setToolTip('add a folder of Lean sources: every *.lean file with theorems becomes cards (review/folders.json)')
        addf.clicked.connect(s.add_folder); bar.addWidget(addf)
        s.modec = QComboBox()
        for k, t in MODES: s.modec.addItem(t, k)
        s.modec.setCurrentIndex([k for k, _ in MODES].index(s.mode)); s.modec.currentIndexChanged.connect(s.set_mode); bar.addWidget(s.modec)
        s.prev = QPushButton('◀'); s.next = QPushButton('▶'); s.prev.setToolTip('previous card (browse mode, Ctrl+Left)'); s.next.setToolTip('next card without answering (Ctrl+Right)')
        s.prev.clicked.connect(lambda: s.step(-1)); s.next.clicked.connect(lambda: s.step(1)); bar.addWidget(s.prev); bar.addWidget(s.next)
        s.jump = QComboBox(); s.jump.setEditable(True); s.jump.setInsertPolicy(QComboBox.NoInsert); s.jump.setMinimumWidth(240)
        s.jump.setToolTip('jump to a card by Lean name'); s.jump.addItems([c['id'] for c in s.cards]); s.jump.setCurrentText('')
        s.jump.activated.connect(lambda i: s.jump_to(s.jump.itemText(i))); bar.addWidget(s.jump)
        bar.addStretch(1)
        s.counts = QLabel(); bar.addWidget(s.counts)
        s.pbar = QProgressBar(); s.pbar.setFixedWidth(180); s.pbar.setTextVisible(True); bar.addWidget(s.pbar)
        s.undob = QPushButton('Undo'); s.undob.setToolTip('undo the last answer (Ctrl+Z)'); s.undob.clicked.connect(s.do_undo); bar.addWidget(s.undob)
        pause = QPushButton('Pause && quit'); pause.setToolTip('everything is already saved; reopen to resume at this card'); pause.clicked.connect(s.close); bar.addWidget(pause)

        sp = QSplitter(); V.addWidget(sp, 1)
        # left: definitions
        left = QWidget(); lv = QVBoxLayout(left); lv.setContentsMargins(0, 0, 6, 0)
        lh = QLabel('<b>Definitions</b> <span style="color:gray">(this card)</span>'); lv.addWidget(lh)
        s.dfilter = QLineEdit(); s.dfilter.setPlaceholderText('filter…'); s.dfilter.textChanged.connect(s.filter_defs); lv.addWidget(s.dfilter)
        s.dscroll = QScrollArea(); s.dscroll.setWidgetResizable(True); s.dwrap = QWidget(); s.dlay = QVBoxLayout(s.dwrap)
        s.dlay.setContentsMargins(0, 0, 4, 0); s.dlay.setSpacing(6); s.dscroll.setWidget(s.dwrap); lv.addWidget(s.dscroll, 1)
        sp.addWidget(left)
        # right: the card
        s.cscroll = QScrollArea(); s.cscroll.setWidgetResizable(True); s.cscroll.setHorizontalScrollBarPolicy(Qt.ScrollBarAlwaysOff)
        cw = QWidget(); s.cscroll.setWidget(cw)
        cv = QVBoxLayout(cw); cv.setContentsMargins(6, 0, 6, 6); cv.setSpacing(10)
        head = QFrame(); head.setObjectName('card'); hv = QVBoxLayout(head); hv.setContentsMargins(16, 12, 16, 14)
        top = QHBoxLayout(); s.name = QLabel(); s.name.setObjectName('title'); s.name.setTextInteractionFlags(Qt.TextSelectableByMouse)
        top.addWidget(s.name, 1); s.badge = QLabel(); s.badge.setObjectName('badge'); top.addWidget(s.badge, 0, Qt.AlignTop); hv.addLayout(top)
        s.meta = QLabel(); s.meta.setObjectName('dim'); hv.addWidget(s.meta)
        s.en = QLabel(); s.en.setWordWrap(True); s.en.setTextInteractionFlags(Qt.TextSelectableByMouse); s.en.setObjectName('english'); hv.addWidget(s.en)
        cv.addWidget(head)
        pf = QFrame(); pf.setObjectName('card'); pv = QVBoxLayout(pf); pv.setContentsMargins(12, 10, 12, 12)
        ph = QHBoxLayout(); ph.addWidget(QLabel('<b>Lean</b>')); s.ptog = QToolButton(); s.ptog.setCheckable(True); s.ptog.setObjectName('link')
        s.ptog.setToolButtonStyle(Qt.ToolButtonTextBesideIcon); s.ptog.toggled.connect(s.toggle_proof); ph.addWidget(s.ptog); ph.addStretch(1)
        hint = QLabel('hover a name for its meaning, click to show it on the left'); hint.setObjectName('dim'); ph.addWidget(hint); pv.addLayout(ph)
        s.stmt = Code(s, s.dark); pv.addWidget(s.stmt)
        s.proof = Code(s, s.dark); pv.addWidget(s.proof)
        cv.addWidget(pf)
        s.sim = SimBox(); cv.addWidget(s.sim)
        s.nosim = QLabel('No simulation for this card (purely general statement).'); s.nosim.setObjectName('dim'); cv.addWidget(s.nosim)
        ans = QFrame(); ans.setObjectName('card'); av = QVBoxLayout(ans); av.setContentsMargins(12, 10, 12, 12)
        s.notee = QLineEdit(); s.notee.setPlaceholderText('note (optional, saved with the answer: why flagged / what to rework)'); av.addWidget(s.notee)
        bh = QHBoxLayout(); av.addLayout(bh)
        for st, txt, key in (('approved', 'Approve   [A]', 'A'), ('flagged', 'Flag for later   [F]', 'F'), ('refuted', 'Refute   [R]', 'R')):
            b = QPushButton(txt); b.setObjectName(st); b.setMinimumHeight(44); b.clicked.connect(lambda _=0, st=st: s.answer(st)); bh.addWidget(b)
            QShortcut(QKeySequence(key), s, activated=lambda st=st: s.answer(st) if not s.notee.hasFocus() else None)
        s.prevans = QLabel(); s.prevans.setObjectName('dim'); s.prevans.setWordWrap(True); av.addWidget(s.prevans)
        cv.addWidget(ans); cv.addStretch(1)
        s.done = QLabel(); s.done.setAlignment(Qt.AlignCenter); s.done.setObjectName('title'); s.done.setWordWrap(True)
        s.right = QWidget(); rv = QVBoxLayout(s.right); rv.setContentsMargins(0, 0, 0, 0); rv.addWidget(s.cscroll); rv.addWidget(s.done); s.done.hide()
        rv.addWidget(s.build_dview())
        sp.addWidget(s.right); sp.setStretchFactor(1, 1); sp.setSizes([370, 1100])
        QShortcut(QKeySequence('Ctrl+Z'), s, activated=s.do_undo)
        QShortcut(QKeySequence('Ctrl+Left'), s, activated=lambda: s.step(-1)); QShortcut(QKeySequence('Ctrl+Right'), s, activated=lambda: s.step(1))
        QShortcut(QKeySequence('Return'), s.notee, activated=lambda: s.notee.clearFocus())
        g = QSettings('um', 'review').value('geom')
        if g: s.restoreGeometry(g)
        else: s.resize(1500, 950)

    def style_(s, dark):
        bg, card, line, dim, txt = (('#1e2127', '#282c34', '#3a3f4b', '#9aa0aa', '#e6e6e6') if dark else
                                    ('#eef0f4', '#ffffff', '#d9dde3', '#6b7280', '#1f2328'))
        s.setStyleSheet(f"""
            QMainWindow, QScrollArea, QScrollArea > QWidget > QWidget {{ background: {bg}; }}
            QFrame#card {{ background: {card}; border: 1px solid {line}; border-radius: 10px; }}
            QFrame#def {{ background: {card}; border: 1px solid {line}; border-radius: 8px; }}
            QFrame#def[hot="true"] {{ border: 2px solid #4c8bf5; }}
            QLabel {{ color: {txt}; background: transparent; }}
            QLabel#title {{ font-size: 20px; font-weight: 600; font-family: monospace; }}
            QLabel#english {{ font-size: 14px; line-height: 140%; padding-top: 6px; }}
            QLabel#dim {{ color: {dim}; }}
            QLabel#kind {{ color: {dim}; font-size: 11px; border: 1px solid {line}; border-radius: 6px; padding: 0 5px; }}
            QLabel#sig {{ background: {bg}; border-radius: 5px; padding: 4px; }}
            QLabel#badge {{ color: white; border-radius: 8px; padding: 3px 10px; font-weight: 600; }}
            QPlainTextEdit#code {{ background: {bg}; border: 1px solid {line}; border-radius: 6px; color: {txt}; }}
            QToolButton#link {{ border: none; color: #4c8bf5; }}
            QPushButton#approved, QPushButton#flagged, QPushButton#refuted {{ color: white; font-size: 15px; font-weight: 600; border: none; border-radius: 8px; }}
            QPushButton#approved {{ background: {COLORS['approved']}; }} QPushButton#approved:hover {{ background: #34b367; }}
            QPushButton#flagged {{ background: {COLORS['flagged']}; }} QPushButton#flagged:hover {{ background: #eaa925; }}
            QPushButton#refuted {{ background: {COLORS['refuted']}; }} QPushButton#refuted:hover {{ background: #e65555; }}
        """)

    # ---- deck logic
    def in_sel(s, c): return c['folder'] in s.sel
    def queue(s):
        cs = [c for c in s.cards if s.in_sel(c)]
        st = s.store
        flag_t = lambda c: st.d['flagged'][c['id']].get('seq', 0)
        if s.mode == 'deck':
            return [c for c in cs if st.status(c['id']) is None] + sorted((c for c in cs if st.status(c['id']) == 'flagged'), key=flag_t)
        if s.mode == 'flagged':   # (stale answers count as unreviewed everywhere)
            return sorted((c for c in cs if st.status(c['id']) == 'flagged'), key=flag_t)
        if s.mode == 'refuted':    # one pass over the refuted cards (answered ones leave the pass)
            return [c for c in cs if st.status(c['id']) == 'refuted' and c['id'] not in s.seen]
        return cs
    def go(s, cid=None):
        if s.parked is not None: s.update_counts(); return      # a definition is shown: the parked card stays as it is
        q = s.queue()
        if cid is None or cid not in [c['id'] for c in q]:
            cid = q[0]['id'] if q else None
        if s.mode == 'all' and cid is None and q: cid = q[0]['id']
        s.cur = cid; s.save_sess(); s.update_counts()
        if cid is None:
            msg = {'deck': 'Deck complete: every card in the selected folders is approved or refuted.',
                   'flagged': 'No flagged cards left in the selected folders.',
                   'refuted': 'No refuted cards left in this pass.', 'all': 'No cards in the selected folders.'}[s.mode]
            s.done.setText('✓\n' + msg + '\n\n(change folders or mode in the toolbar)'); s.done.show(); s.cscroll.hide(); s.clear_defs(); return
        s.done.hide(); s.cscroll.show(); s.show_card(s.by[cid])
    def step(s, d):
        if s.parked is not None: return
        q = s.queue(); ids = [c['id'] for c in q]
        if not ids: return
        i = ids.index(s.cur) if s.cur in ids else 0
        s.go(ids[(i + d) % len(ids)])
    def jump_to(s, cid):
        if cid not in s.by: return
        s.unpark(); c = s.by[cid]
        if c['folder'] not in s.sel: s.sel.add(c['folder'])
        if cid not in [x['id'] for x in s.queue()]:
            s.mode = 'all'; s.modec.blockSignals(True); s.modec.setCurrentIndex(3); s.modec.blockSignals(False)
        s.go(cid)
    def answer(s, st):
        if not s.cur or s.parked is not None: return
        c = s.by[s.cur]; old = s.store.put(c, st, s.notee.text().strip()); s.undo.append((c['id'], old, set(s.seen)))
        if s.mode == 'refuted': s.seen.add(c['id'])
        if s.mode == 'all':
            ids = [x['id'] for x in s.queue()]; i = ids.index(c['id']); s.go(ids[(i + 1) % len(ids)] if i + 1 < len(ids) else ids[-1])
        else:
            q = [x['id'] for x in s.queue() if x['id'] != c['id']]
            s.go(q[0] if q else c['id'] if c['id'] in [x['id'] for x in s.queue()] else None)
    def do_undo(s):
        if not s.undo or s.parked is not None: return
        cid, old, seen = s.undo.pop(); s.store.restore(cid, old); s.seen = seen; s.go(cid)
    def set_mode(s, i):
        s.mode = s.modec.itemData(i); s.seen = set(); s.go(s.cur)
    def fill_menu(s):
        s.fmenu.clear()
        for f in s.folders:
            cs = [c for c in s.cards if c['folder'] == f]; n = {k: sum(s.store.status(c['id']) == k for c in cs) for k in STATUSES}
            a = QAction('%s   (%d · ✓%d ⚑%d ✗%d)' % (f[2:] if f[:2].strip().isdigit() else f, len(cs), n['approved'], n['flagged'], n['refuted']), s.fmenu)
            a.setCheckable(True); a.setChecked(f in s.sel); a.toggled.connect(lambda on, f=f: s.toggle_folder(f, on)); s.fmenu.addAction(a)
        s.fmenu.addSeparator()
        for t, fs in (('All facts (no helpers)', [f for f in s.folders if not f.endswith('helpers')]), ('Everything', s.folders)):
            a = QAction(t, s.fmenu); a.triggered.connect(lambda _=0, fs=fs: (setattr(s, 'sel', set(fs)), s.go(s.cur))); s.fmenu.addAction(a)
    def toggle_folder(s, f, on):
        (s.sel.add if on else s.sel.discard)(f); s.go(s.cur)
    def update_counts(s):
        cs = [c for c in s.cards if s.in_sel(c)]
        n = {k: sum(s.store.status(c['id']) == k for c in cs) for k in STATUSES}
        s.counts.setText(f"<span style='color:{COLORS['approved']}'>✓ {n['approved']}</span> &nbsp; <span style='color:{COLORS['flagged']}'>⚑ {n['flagged']}</span>"
                         f" &nbsp; <span style='color:{COLORS['refuted']}'>✗ {n['refuted']}</span> &nbsp; ○ {len(cs) - sum(n.values())}")
        s.pbar.setMaximum(max(1, len(cs))); s.pbar.setValue(n['approved'] + n['refuted']); s.pbar.setFormat('%v / %m decided')
        s.fbtn.setText('Folders (%d/%d) ▾' % (len(s.sel), len(s.folders)))
        s.undob.setEnabled(bool(s.undo))
    def save_sess(s):
        jsave(os.path.join(PROG, 'session.json'), {'folders': sorted(s.sel), 'mode': s.mode, 'current': s.cur})
    def closeEvent(s, e):
        s.save_sess(); QSettings('um', 'review').setValue('geom', s.saveGeometry()); super().closeEvent(e)

    def resizeEvent(s, e):
        super().resizeEvent(e); QTimer.singleShot(0, s.fit_sim)     # after the column has been laid out at the new size
    def fit_sim(s):
        """Height of the 3D view = what is left of the card column, so the whole column fits the window (min 150, max 430)."""
        sim = getattr(s, 'sim', None)
        if sim is None or sim.view is None or sim.isHidden() or s.cscroll.isHidden(): return
        cw = s.cscroll.widget(); v = sim.view
        v.setFixedHeight(150); cw.layout().invalidate(); cw.layout().activate()     # measure with the view at its minimum
        need = cw.heightForWidth(s.cscroll.viewport().width()) if cw.hasHeightForWidth() else cw.sizeHint().height()
        v.setFixedHeight(min(430, max(150, s.cscroll.viewport().height() - (need - 150))))
    def build_dview(s):
        s.dview = QWidget(); dv = QVBoxLayout(s.dview); dv.setContentsMargins(0, 0, 0, 0)
        bar = QHBoxLayout(); s.dv_back = QPushButton(); s.dv_back.setToolTip('leave this definition: back to the parked proof (nothing is changed)')
        s.dv_back.clicked.connect(s.unpark); bar.addWidget(s.dv_back); bar.addStretch(1); dv.addLayout(bar)
        s.dv_scroll = QScrollArea(); s.dv_scroll.setWidgetResizable(True); s.dv_scroll.setHorizontalScrollBarPolicy(Qt.ScrollBarAlwaysOff)
        dw = QWidget(); s.dv_scroll.setWidget(dw); dl = QVBoxLayout(dw); dl.setContentsMargins(6, 0, 6, 6); dl.setSpacing(10)
        head = QFrame(); head.setObjectName('card'); hv = QVBoxLayout(head); hv.setContentsMargins(16, 12, 16, 14)
        s.dv_name = QLabel(); s.dv_name.setObjectName('title'); s.dv_name.setWordWrap(True); s.dv_name.setTextInteractionFlags(Qt.TextSelectableByMouse)
        s.dv_meta = QLabel(); s.dv_meta.setObjectName('dim')
        s.dv_en = QLabel(); s.dv_en.setObjectName('english'); s.dv_en.setWordWrap(True); s.dv_en.setTextInteractionFlags(Qt.TextSelectableByMouse)
        s.dv_doc = QLabel(); s.dv_doc.setObjectName('dim'); s.dv_doc.setWordWrap(True)
        for w in (s.dv_name, s.dv_meta, s.dv_en, s.dv_doc): hv.addWidget(w)
        dl.addWidget(head)
        s.dv_sig = Code(s, s.dark); s.dv_src = Code(s, s.dark)
        for title, code in (('Statement', s.dv_sig), ('Full Lean source', s.dv_src)):
            f = QFrame(); f.setObjectName('card'); fv = QVBoxLayout(f); fv.setContentsMargins(12, 10, 12, 12)
            fv.addWidget(QLabel('<b>%s</b>' % title)); fv.addWidget(code); dl.addWidget(f)
        dl.addStretch(1); dv.addWidget(s.dv_scroll, 1); s.dview.hide()
        return s.dview
    def park(s, k):
        """Halt the reviewed card (its answers are untouched) and show definition k in full in the main column."""
        if s.parked is None: s.parked = {'cid': s.cur}
        d = s.defs[k]; s.done.hide(); s.cscroll.hide(); s.dview.show()
        s.dv_back.setText('◀ Back to ' + (s.by[s.parked['cid']]['short'] if s.parked['cid'] else 'the deck'))
        s.dv_name.setText(esc(k)); s.dv_meta.setText('%s  ·  %s:%d' % (d['kind'], d['file'], d['line']))
        s.dv_en.setText(rich(d['en'] or d['doc']) if (d['en'] or d['doc']) else '<i>No plain-English entry.</i>')
        s.dv_doc.setText(('Lean doc: ' + rich(d['doc'])) if d['en'] and d['doc'] and d['doc'] != d['en'] else '')
        s.dv_doc.setVisible(bool(s.dv_doc.text()))
        s.dv_sig.set(d['sig']); s.dv_src.set(d['source'] or d['sig']); s.dv_scroll.verticalScrollBar().setValue(0)
    def unpark(s):
        if s.parked is None: return
        cid = s.parked['cid']; s.parked = None; s.dview.hide(); s.go(cid)
    def add_folder(s):
        d = QFileDialog.getExistingDirectory(s, 'Add a folder of Lean sources (every *.lean file with theorems is read)', HERE)
        if not d: return
        cfg = jload(FOLDERS, {}); fs = cfg.get('lean_folders', [])
        if d not in fs: fs.append(d); jsave(FOLDERS, {'lean_folders': fs})
        r = subprocess.run([sys.executable, os.path.join(HERE, 'extract.py')], capture_output=True, text=True)
        QMessageBox.information(s, 'Lean folder added', 'Saved in review/folders.json.\n\n' + (r.stdout.strip() or r.stderr.strip()[-600:]) +
                                '\n\nReopen the review to see its cards (extract.py --sim makes their simulations).')
    # ---- card display
    def tok(s, w):
        if not w or not s.cur: return None
        return s.by[s.cur].get('tokmap', {}).get(w)
    def show_card(s, c):
        st, e = s.store.entry(c['id'])
        s.name.setText(esc(c['id']))
        stale = s.store.stale(c['id'])
        s.badge.setText('Modified since %s' % LABEL[s.store.raw(c['id'])[0]].lower() if stale else LABEL[st])
        s.badge.setStyleSheet('background:%s' % ('#4c8bf5' if stale else COLORS[st]))
        q = s.queue(); ids = [x['id'] for x in q]
        pos = ('card %d of %d in this deck' % (ids.index(c['id']) + 1, len(ids))) if c['id'] in ids else ''
        s.meta.setText('%s  ·  %s:%d  ·  %s%s' % (c['folder'][2:], c['file'], c['line'], 'fact' if c['kind'] == 'fact' else 'helper lemma',
                                                  ('  ·  ' + pos) if pos else ''))
        s.en.setText(rich(c['doc']) if c['doc'] else '<i>No docstring: read the Lean statement below.</i>')
        s.stmt.set(c['statement'])
        lines = c['proof'].strip('\n').split('\n')
        long_ = len(lines) > 5
        s.proof.set(c['proof'].strip('\n'))
        s.ptog.blockSignals(True); s.ptog.setChecked(not long_); s.ptog.blockSignals(False); s.toggle_proof(not long_)
        s.ptog.setVisible(long_)   # short proofs (<= 5 lines) are shown in full, no dropdown
        sims = s.simsof.get(c['id'], [])
        s.sim.setVisible(bool(sims)); s.nosim.setVisible(not sims)
        if sims: s.sim.set(sims)
        s.notee.setText(e['note'] if e else '')
        if stale:
            ost, oe = s.store.raw(c['id'])
            s.prevans.setText('The Lean text changed after it was %s on %s%s: review it again.' % (LABEL[ost].lower(), oe['time'], (' — “%s”' % oe['note']) if oe['note'] else ''))
        else:
            s.prevans.setText(('Current answer: %s on %s%s' % (LABEL[st], e['time'], (' — “%s”' % e['note']) if e['note'] else '')) if e else '')
        s.show_defs(c)
        s.cscroll.verticalScrollBar().setValue(0); s.fit_sim()
    def toggle_proof(s, on):
        n = s.proof.toPlainText().count('\n') + 1
        s.proof.setVisible(on); s.stmt.setVisible(not on)
        s.ptog.setText(('hide full proof (%d lines)' if on else 'show full proof (%d lines)') % n)
        s.ptog.setArrowType(Qt.DownArrow if on else Qt.RightArrow)

    # ---- definitions panel
    def clear_defs(s):
        while s.dlay.count():
            w = s.dlay.takeAt(0).widget()
            if w: w.hide(); w.setParent(None); w.deleteLater()
        s.def_widgets = {}
    def show_defs(s, c):
        s.clear_defs()
        for title, keys in (('In the statement', c['defs']), ('Used in the proof', c['defs_proof'])):
            keys = [k for k in keys if k in s.defs]
            if not keys: continue
            h = QLabel('<b>%s</b> (%d)' % (title, len(keys))); h.setObjectName('dim'); s.dlay.addWidget(h)
            for k in keys:
                w = DefCard(k, s.defs[k], s); s.def_widgets[k] = w; s.dlay.addWidget(w)
        s.dlay.addStretch(1); s.filter_defs(s.dfilter.text()); s.dscroll.verticalScrollBar().setValue(0)
    def filter_defs(s, t):
        t = t.lower()
        for k, w in s.def_widgets.items():
            d = s.defs[k]; w.setVisible(not t or t in k.lower() or t in (d['en'] + d['doc']).lower())
    def focus_def(s, k):
        w = s.def_widgets.get(k)
        if not w: return
        s.dfilter.setText(''); s.dscroll.ensureWidgetVisible(w, 0, 40); w.flash(True)
        QTimer.singleShot(1200, lambda: w.flash(False))


def main():
    app = QApplication(sys.argv); app.setStyle('Fusion'); app.setApplicationName('UM proof review')
    w = Win(); w.show(); sys.exit(app.exec())


if __name__ == '__main__':
    main()
