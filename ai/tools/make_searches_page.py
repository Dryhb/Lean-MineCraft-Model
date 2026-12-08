#!/usr/bin/env python3
"""Build docs/searches.html (brute-force search results: cubic_force flying machines among N blocks in a 4x4x4 cube).
Numbers are edited by hand in RUNS below (the result databases are git-ignored); every claim is tagged [H] (measured / unproved).
Run: python3 ai/tools/make_searches_page.py"""
import os, html, datetime
ROOT = os.path.dirname(os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
e = html.escape
RUNS = [  # (run, what, roots, size, result, status)
    ('5', 'N=5 blocks in the 4x4x4 cube', 'piston gets one block update', '4.5e6 states pass the prunes (index search 4 s)', '12 flying orbits', 'done'),
    ('6', 'N=6 blocks', 'piston gets one block update (needs a redstone block)', '2.09e9 engine runs, 1.18e9 pass the prunes; 837 s wall, 9,693 CPU-s on 12 threads (lazy search)',
     '1,467 flying orbits: 1452 of period 10, 15 of period 17; BF post analysis: 24 irreducible classes (17 with the north-south merge)', 'done'),
    ('7', 'N=6 blocks', 'an observer FIRES (no redstone block needed; contains the 10gt engine)', '9.46e9 engine runs, 5.37e9 states pass the prunes; 4,747 s wall on 12 threads (3 sessions, resumed from checkpoints)',
     '1,284 flagged orbits; Lean re-check: 1,282 flying (1245 of period 10, 37 of period 17), 2 false cycles (dead after 18 gt)', 'done'),
]
FIND = [
    ('Mirror symmetry', 'The north-south mirror is not an engine symmetry for fire / pulse starts (262 of the 1041 known flying block sets of run 6 differ under it; for block-update starts 0 of 1041). East-west mirror and translation are symmetries for all three start kinds (0 of 1041). Fire runs therefore use the east-west mirror rule only (~1.5x the runs). [H, measured]'),
    ('False cycles in the repeat detection', 'The engine snapshot used to detect a repeat ignores the block a moving piston carries (and cached / source / progressO). Two states can look equal although a carried observer is powered in one and not in the other, so a machine that moves one block and stops can be reported as flying. All flagged machines of runs 5-7 (2,763) were replayed on the Lean model (umtest, 220 ticks, flying only if a period with displacement repeats at least 3 times; the median is 21.6 cycles): 2,761 confirmed with the same period and displacement, the 2 false cycles are in run 7 and are marked in the database. The locked C engine is not changed. [H, empirical: tens of cycles, not a proof of eternal flight]'),
    ('Why the 10gt engine was missing from run 6', 'The run 6 trigger is a block update to a powered piston, which needs a redstone block; the 10gt engine (2 observers, 2 slime blocks, 2 sticky pistons) is started by an observer fire. Run 7 searches those starts. [H]'),
]
CSS = """
:root{--bg:#f6f7f9;--card:#fff;--fg:#1f2328;--dim:#667;--line:#d8dce2;--acc:#4c6fd8;--gold:#c99a2e;--ok:#2e8b57}
@media (prefers-color-scheme:dark){:root{--bg:#16181c;--card:#20242a;--fg:#e6e6e6;--dim:#9aa;--line:#353b44}}
body{margin:0;font:16px/1.5 system-ui,sans-serif;background:var(--bg);color:var(--fg)}main{max-width:900px;margin:0 auto;padding:28px 16px}
a{color:var(--acc)}.dim{color:var(--dim)}.lean{font-size:12px;color:var(--dim);font-family:ui-monospace,monospace}
.card{background:var(--card);border:1px solid var(--line);border-radius:10px;padding:12px 16px;margin:10px 0}
.badge{display:inline-block;padding:2px 10px;border-radius:999px;font-size:13px;font-weight:600;color:#fff;background:var(--ok)}.badge.p{background:var(--gold)}
h3{margin:4px 0}table{border-collapse:collapse;width:100%;font-size:14px}td,th{border-top:1px solid var(--line);padding:4px 6px;text-align:left;vertical-align:top}
"""
runs = ''.join(f'<div class="card"><h3>Run {e(r[0])}: {e(r[1])} <span class="badge{" p" if r[5] != "done" else ""}">{e(r[5])}</span></h3>'
               f'<p class="lean">start: {e(r[2])}</p><p>{e(r[3])}</p><p><b>{e(r[4])}</b></p></div>' for r in RUNS)
finds = ''.join(f'<div class="card"><h3>{e(a)}</h3><p>{e(b)}</p></div>' for a, b in FIND)
page = f"""<!doctype html><html lang="en"><head><meta charset="utf-8"><meta name="viewport" content="width=device-width, initial-scale=1">
<title>Ultimate_Model: brute-force searches</title><style>{CSS}</style></head><body><main>
<p><a href="index.html">← Ultimate_Model</a> · <a href="engines.html">Simulation engines</a></p>
<h1>Brute-force searches</h1>
<p>Problem <code>cubic_force_lazy</code>: flying machines made of N blocks (pistons, sticky pistons, slime, observers, redstone blocks, plain blocks) in a 4x4x4 cube,
found by the lazy (trace-guided) search <code>umcube_lazy</code> on the C flat engine. Results are empirical (the C engine is untrusted; nothing here is proved): every flying machine is a candidate
to be replayed on the Lean model. Searches are started from the test bench (BF manage, resumable), results are browsed and collapsed in the tabs BF results and BF post analysis.</p>
<h2>Runs</h2>{runs}<h2>Findings</h2>{finds}
<h2>Where to read more</h2><ul>
<li><code>ai/flat/README.md</code>: the flat C engine, lazy search, GUI mode, checkpointing, findings</li>
<li><code>ai/flat/IDEAS_lazy.md</code>: ideas to speed the search up</li>
<li><code>ai/testing/bruteforce/BF_PROBLEMS_FEATURES.md</code>: problems, runs, post analysis, slideshow</li>
<li><code>ai/testing/README.md</code>: the test bench GUI (BF post analysis tab)</li></ul>
<p class="lean">Generated {datetime.date.today().isoformat()} by ai/tools/make_searches_page.py.</p>
</main></body></html>"""
open(os.path.join(ROOT, 'docs', 'searches.html'), 'w', encoding='utf-8').write(page)
print('docs/searches.html written')
