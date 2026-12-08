#!/usr/bin/env python3
"""Build docs/index.html (GitHub Pages home) from the HOME table of docs/BEST_BOUNDS.md.
Run: python3 ai/tools/make_home.py   (after editing the table between <!-- HOME:BEGIN --> and <!-- HOME:END -->)."""
import os, re, html
ROOT = os.path.dirname(os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
MYREN = "https://www.reddit.com/r/redstone/comments/n74fh3/comment/gxbe25t/?context=3"
md = open(os.path.join(ROOT, 'docs', 'BEST_BOUNDS.md'), encoding='utf-8').read()
block = md.split('<!-- HOME:BEGIN -->')[1].split('<!-- HOME:END -->')[0]
rows = []
for ln in block.strip().splitlines():
    cells = [c.strip().replace('\\|', '|') for c in re.split(r'(?<!\\)\|', ln.strip())[1:-1]]
    if len(cells) == 5: rows.append(cells)
e = html.escape
best, rest, myren = rows[0], rows[1:-1], rows[-1]
def row(r, cls=''):
    return (f'<div class="row {cls}"><div class="hyp">{e(r[0])}<div class="lean">{e(r[4])} · {e(r[3])} · {e(r[1])}</div></div>'
            f'<div class="spd">≤ {e(r[2])} <span>b/s</span></div></div>')
page = f"""<!doctype html><html lang="en"><head><meta charset="utf-8"><meta name="viewport" content="width=device-width, initial-scale=1">
<title>Ultimate_Model</title><style>
:root{{--bg:#f6f7f9;--card:#fff;--fg:#1f2328;--dim:#667;--line:#d8dce2;--acc:#4c6fd8;--gold:#c99a2e}}
@media (prefers-color-scheme:dark){{:root{{--bg:#16181c;--card:#20242a;--fg:#e6e6e6;--dim:#9aa;--line:#353b44}}}}
body{{margin:0;font:16px/1.5 system-ui,sans-serif;background:var(--bg);color:var(--fg)}}main{{max-width:900px;margin:0 auto;padding:28px 16px}}
a{{color:var(--acc)}}.btn{{display:inline-block;padding:10px 16px;border-radius:8px;background:var(--acc);color:#fff;text-decoration:none;font-weight:600}}
.shiny{{margin:22px 0;padding:22px;border-radius:14px;border:2px solid var(--gold);background:linear-gradient(135deg,rgba(201,154,46,.18),rgba(76,111,216,.12));text-align:center}}
.shiny .f{{font-size:28px;font-weight:700}}.shiny .h{{color:var(--dim)}}
dl{{display:grid;grid-template-columns:max-content 1fr;gap:4px 14px}}dt{{font-weight:700;font-family:ui-monospace,monospace}}
.row{{display:flex;justify-content:space-between;gap:12px;background:var(--card);border:1px solid var(--line);border-radius:10px;padding:12px 14px;margin:8px 0}}
.row .spd{{font-weight:700;white-space:nowrap;text-align:right}}.row .spd span{{font-weight:400;color:var(--dim)}}.lean{{font-size:12px;color:var(--dim);font-family:ui-monospace,monospace}}
.row.myren{{opacity:.75;border-style:dashed}}
@media (max-width:600px){{.row{{flex-direction:column}}.row .spd{{text-align:left}}}}
</style></head><body><main>
<h1>Ultimate_Model</h1>
<p>A Lean 4 model of the Minecraft Java 26.3 game code that matters for <b>flying machines</b> (pistons, slime, honey,
observers, redstone blocks, tick order), written to <b>prove</b> facts about the game. Current goal: lower the proved upper
bound on flying-machine speed below <a href="{MYREN}">Myren's 80/13 b/s</a>.</p>
<p><a class="btn" href="blueprint.html">Lean proof blueprint →</a> <a class="btn" href="engines.html">Simulation engines →</a> <a class="btn" href="searches.html">Brute-force searches →</a></p>
<h2>Speed bounds</h2>
<div class="shiny"><div class="h">best proved bound, slime allowed</div><div class="f">speed ≤ {e(best[2])} b/s</div>
<div class="h">{e(best[0])} · {e(best[3])} <code>{e(best[4])}</code></div></div>
<h3>Definitions</h3><dl>
<dt>C</dt><dd>real blocks of the machine (pistons, slime, observers, …; not heads or moving shells)</dd>
<dt>n</dt><dd>pistons (normal or sticky)</dd><dt>m</dt><dd>non-piston blocks, m = C − n</dd>
<dt>r</dt><dd>rows: lines parallel to the travel direction d that contain a block</dd>
<dt>u</dt><dd>rows that contain a block but no piston</dd>
<dt>axis-only</dt><dd>every moved block moves along the travel axis</dd>
<dt>valid machine</dt><dd>periodic: after T game ticks without 0-tick placements it is the start state shifted by v; speed = 20·|v|/T b/s</dd>
</dl>
<h3>Best bound per category</h3>
{''.join(row(r) for r in rows[:-1])}
{row(myren, 'myren')}
<p class="lean">[P] proved in Lean (no sorry, standard axioms) · [H] relies on tracked hypotheses. Details:
docs/BEST_BOUNDS.md, docs/NEW_BOUNDS_2026-11-29.pdf · <a href="{MYREN}">Myren's original argument</a></p>
</main></body></html>"""
open(os.path.join(ROOT, 'docs', 'index.html'), 'w', encoding='utf-8').write(page)
print('docs/index.html:', len(rows), 'rows')
