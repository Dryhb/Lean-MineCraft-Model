"""Slideshow of 3D views for the BF tabs: ONE window holding an embedded 3D viewer. A list of items (label, blocks in world coords, umtest trigger
line, ticks) is replayed with umtest (own process, nice 10; the next and previous items are prefetched) and each trace is loaded into the same
viewer (Viewer3D.load_trace; the matplotlib fallback viewer is replaced instead). Left / Right (also Up / Down) = previous / next item (wraps); Escape or Ctrl+W closes;
they replace the viewer's own Left / Right tick stepping (use its timeline bar). Used by BF results and BF post analysis.
(No application-wide event filter: it crashes inside QtWebEngine.)"""
from PySide6.QtCore import Qt, QTimer
from PySide6.QtGui import QShortcut, QKeySequence
from PySide6.QtWidgets import QWidget, QHBoxLayout, QVBoxLayout, QPushButton, QLabel, QMessageBox
from resultstab import Replay, UMTEST

_threads = []   # running replay threads: kept referenced until they have finished (`done` is emitted before the thread ends), also after the window is closed


class Slideshow(QWidget):
    """items: [{"label", "blocks", "trig", "ticks"}]; make_view(trace_path) -> a viewer widget (gui.mkview)."""
    AHEAD = 2
    def __init__(s, parent, items, make_view, log=lambda m: None):
        super().__init__(None); s.items, s.make_view, s.log = items, make_view, log
        s.i = 0; s.cache = {}; s.busy = None; s.rep = None; s.view = None
        s.setWindowTitle("Slideshow"); s.setAttribute(Qt.WA_DeleteOnClose); s.resize(1150, 850)
        v = QVBoxLayout(s); v.setContentsMargins(2, 2, 2, 2)
        r = QHBoxLayout(); b1, b2, b3 = QPushButton("< Previous (Left)"), QPushButton("Next (Right) >"), QPushButton("Close")
        b1.clicked.connect(lambda: s.step(-1)); b2.clicked.connect(lambda: s.step(1)); b3.clicked.connect(s.close)
        s.lab = QLabel(); s.lab.setTextInteractionFlags(Qt.TextSelectableByMouse); s.lab.setWordWrap(True)
        for b in (b1, b2): b.setFocusPolicy(Qt.NoFocus); r.addWidget(b)
        r.addWidget(s.lab, 1); b3.setFocusPolicy(Qt.NoFocus); r.addWidget(b3); v.addLayout(r)
        s.box = QVBoxLayout(); v.addLayout(s.box, 1); s.st = QLabel("replaying ..."); v.addWidget(s.st)
        for k, d in (("Left", -1), ("Up", -1), ("Right", 1), ("Down", 1)): QShortcut(QKeySequence(k), s, activated=lambda d=d: s.step(d))
        for k in ("Escape", "Ctrl+W"): QShortcut(QKeySequence(k), s, activated=s.close)
        s.show_item(0)

    def step(s, d): s.show_item((s.i + d) % len(s.items))

    def show_item(s, i):
        s.i = i; it = s.items[i]; s.lab.setText(f"<b>{i + 1} / {len(s.items)}</b>  {it['label']}")
        s.setWindowTitle(f"Slideshow {i + 1}/{len(s.items)}")
        if i in s.cache: s.display(i)
        else: s.st.setText("replaying ..."); s.prefetch(i)
        n = len(s.items)
        for d in range(1, s.AHEAD + 1):
            for j in ((i + d) % n, (i - d) % n): s.prefetch(j)

    def prefetch(s, i):
        if i in s.cache or s.busy is not None: return
        if not UMTEST.exists(): s.st.setText("umtest binary missing (cd ai/lean && lake build umtest)"); return
        it = s.items[i]; s.busy = i; r = s.rep = Replay(it["blocks"], it["trig"], it["ticks"])
        _threads.append(r); r.finished.connect(lambda r=r: _threads.remove(r))
        r.done.connect(lambda tr, err, i=i: s.replayed(i, tr, err)); r.start()

    def replayed(s, i, tr, err):
        s.busy = None; s.cache[i] = tr or None
        if not tr: s.st.setText(f"replay failed: {err}")
        if i == s.i: s.display(i)
        n = len(s.items)   # next missing item: the current one first, then the neighbours
        nxt = next((j for j in [s.i] + [(s.i + d) % n for k in range(1, s.AHEAD + 1) for d in (k, -k)] if j not in s.cache), None)
        if nxt is not None: QTimer.singleShot(0, lambda: s.prefetch(nxt))

    def display(s, i):
        tr = s.cache.get(i)
        if not tr: return
        if s.view is not None and hasattr(s.view, "load_trace"): s.view.load_trace(tr)
        else:
            old = s.view; s.view = s.make_view(tr); s.view.setParent(s); s.view.setWindowFlags(Qt.Widget); s.box.addWidget(s.view); s.view.show()
            if old is not None: s.box.removeWidget(old); old.close(); old.deleteLater()
            for sc in s.view.findChildren(QShortcut):   # the viewer's Left / Right (tick stepping) would be ambiguous with ours
                if sc.key().toString() in ("Left", "Right"): sc.setEnabled(False)
        s.st.setText("Left / Right (or Up / Down): previous / next result | Esc / Ctrl+W: close | tick stepping: the viewer's timeline bar")

    def closeEvent(s, e):
        if s.rep is not None:
            try: s.rep.done.disconnect()
            except (RuntimeError, TypeError): pass
        super().closeEvent(e)


def start(parent, items, make_view, log=lambda m: None):
    """open a slideshow over items; empty -> message. The window is returned (keep a reference)."""
    if not items: return QMessageBox.information(parent, "Slideshow", "nothing selected")
    s = Slideshow(parent, items, make_view, log); s.show(); log(f"slideshow of {len(items)} items"); return s
