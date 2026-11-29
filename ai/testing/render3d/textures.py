#!/usr/bin/env python3
"""Build render3d/vendor/assets.js (what page.html loads) from
   vendor/base.json (vanilla, from fetch_assets.py) + resource packs (zip or folder, later = higher priority) + built-in UM textures.
Settings: render3d/textures.json {"packs": [path, ...], "arrows": bool, "moving": bool}.
Packs are read only (PNG + JSON under assets/minecraft/{textures/block,models/block,blockstates}); nothing is extracted or executed.
Usage: textures.py  (rebuild with the saved settings)."""
import os, sys, json, zipfile, base64
from PySide6.QtCore import QBuffer, QByteArray, QIODevice, QPointF, Qt
from PySide6.QtGui import QImage, QPainter, QColor, QPen, QPolygonF, QGuiApplication

HERE = os.path.dirname(os.path.abspath(__file__)); V = os.path.join(HERE, 'vendor')
BASE, OUT, CFG = os.path.join(V, 'base.json'), os.path.join(V, 'assets.js'), os.path.join(HERE, 'textures.json')
DEFAULT = {'packs': [], 'arrows': True, 'moving': True}

def settings():
    try: return dict(DEFAULT, **json.load(open(CFG)))
    except Exception: return dict(DEFAULT)
def save_settings(s): json.dump(s, open(CFG, 'w'), indent=1)

def pack_files(path):
    """-> {rel path under assets/minecraft/: bytes} for the files we use; the pack may sit one folder deep in the zip."""
    want = lambda r: (r.startswith('textures/block/') and r.endswith('.png')) or (r.startswith(('models/block/', 'blockstates/')) and r.endswith('.json'))
    out = {}
    if os.path.isdir(path):
        for d, _, fs in os.walk(path):
            for f in fs:
                p = os.path.join(d, f).replace(os.sep, '/'); i = p.find('assets/minecraft/')
                if i >= 0 and want(p[i + 17:]): out[p[i + 17:]] = open(p, 'rb').read()
    else:
        with zipfile.ZipFile(path) as z:
            for n in z.namelist():
                i = n.find('assets/minecraft/')
                if i >= 0 and want(n[i + 17:]) and '_overlay/' not in n[:i]: out[n[i + 17:]] = z.read(n)
    return out

def png_b64(img):
    ba = QByteArray(); b = QBuffer(ba); b.open(QIODevice.WriteOnly); img.save(b, 'PNG'); return base64.b64encode(bytes(ba)).decode()

def arrow(img, colour=QColor(255, 255, 255, 230)):
    """draw an up-pointing arrow (texture top = piston head side) in the middle of the texture."""
    img = img.convertToFormat(QImage.Format_ARGB32); p = QPainter(img); s = img.width() / 16
    p.setPen(QPen(QColor(0, 0, 0, 200), 0.6 * s)); p.setBrush(colour)
    p.drawPolygon(QPolygonF([QPointF(x * s, y * s) for x, y in ((8, 4), (12, 9), (9.5, 9), (9.5, 13), (6.5, 13), (6.5, 9), (4, 9))])); p.end()
    return img

def moving_tex():
    img = QImage(16, 16, QImage.Format_ARGB32); img.fill(QColor(170, 60, 230, 90)); p = QPainter(img)
    p.setPen(QPen(QColor(215, 140, 255, 230), 1)); p.drawRect(0, 0, 15, 15); p.end(); return img

def build(log=print):
    S = settings(); base = json.load(open(BASE)); atlas = QImage.fromData(base64.b64decode(base['atlas'].split(',', 1)[1]))
    tex = {}
    for k, (u, v, du, dv) in base['uv'].items():
        if k.startswith('block/'): tex[k] = atlas.copy(u, v, du, min(du, dv))   # animated strips: first frame
    bst, mod = dict(base['blockstates']), dict(base['models'])
    for pk in S['packs']:
        try: fs = pack_files(pk)
        except Exception as e: log('pack %s: %s' % (pk, e)); continue
        nt = nm = 0
        for r, data in fs.items():
            try:
                if r.endswith('.png'):
                    img = QImage.fromData(data)
                    if img.isNull(): continue
                    tex['block/' + r[15:-4]] = img.copy(0, 0, img.width(), min(img.width(), img.height())); nt += 1
                else:
                    j = json.loads(data.decode('utf-8-sig'))
                    if r.startswith('models/'): mod[r[7:-5]] = j
                    else: bst[r[12:-5]] = j
                    nm += 1
            except Exception as e: log('pack %s %s: %s' % (os.path.basename(pk), r, e))
        log('pack %s: %d textures, %d models/blockstates' % (os.path.basename(pk), nt, nm))
    if S['arrows']:
        for k in ('block/piston_side', 'block/piston_side_sticky'):
            if k in tex: tex[k] = arrow(tex[k])
    if S['moving']:
        tex['block/um_moving'] = moving_tex()
        f = {d: {'uv': [0, 0, 16, 16], 'texture': '#all'} for d in ('down', 'up', 'north', 'south', 'west', 'east')}
        mod['block/um_moving'] = {'textures': {'all': 'block/um_moving', 'particle': 'block/um_moving'}, 'elements': [{'from': [3, 3, 3], 'to': [13, 13, 13], 'faces': f}]}
        bst['moving_piston'] = {'variants': {'': {'model': 'minecraft:block/um_moving'}}}
    # shelf-pack all block textures into a new atlas
    items = sorted(tex.items(), key=lambda kv: (-kv[1].height(), kv[0])); W = 1024; x = y = sh = 0; uv = {}
    for k, im in items:
        if x + im.width() > W: x, y, sh = 0, y + sh, 0
        uv[k] = [x, y, im.width(), im.height()]; x += im.width(); sh = max(sh, im.height())
    H = 1
    while H < y + sh: H *= 2
    out = QImage(W, H, QImage.Format_ARGB32); out.fill(Qt.transparent); p = QPainter(out)
    for k, im in items: p.drawImage(uv[k][0], uv[k][1], im)
    p.end()
    js = {'version': base['version'], 'blocks': base['blocks'], 'uv': uv, 'blockstates': bst, 'models': mod, 'atlas': 'data:image/png;base64,' + png_b64(out)}
    open(OUT, 'w').write('window.ASSETS=' + json.dumps(js, separators=(',', ':')) + ';')
    log('built %s: %d textures, atlas %dx%d' % (os.path.basename(OUT), len(uv), W, H)); return OUT

if __name__ == '__main__':
    a = QGuiApplication.instance() or QGuiApplication(sys.argv[:1]); build()
