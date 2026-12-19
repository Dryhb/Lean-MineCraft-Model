#!/usr/bin/env python3
"""Build docs/engines.html (catalogue of simulation engines) from ai/engines/<version>/<model>/model.json.
Run: python3 ai/tools/make_engines_page.py   (schema: ai/engines/schema.md)."""
import os, sys, json, html, glob, datetime
ROOT = os.path.dirname(os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
ENG = os.path.join(ROOT, 'ai', 'engines')
REQ = ['id', 'version', 'name', 'status', 'summary', 'blocks', 'features', 'limits', 'entry_points',
       'validation', 'java_refs', 'files', 'derived_from', 'updated']
STATUS = ('working', 'in progress', 'planned')
e = html.escape

def fail(path, msg):
    sys.exit(f'make_engines_page: {os.path.relpath(path, ROOT)}: {msg}')

def load(path):
    try: m = json.load(open(path, encoding='utf-8'))
    except json.JSONDecodeError as x: fail(path, f'invalid JSON: {x}')
    miss = [k for k in REQ if k not in m]
    if miss: fail(path, 'missing required field(s): ' + ', '.join(miss))
    if m['status'] not in STATUS: fail(path, f"status {m['status']!r} not one of {STATUS}")
    for f in m['features']:
        for k in ('name', 'supported', 'note'):
            if k not in f: fail(path, f'feature {f!r} missing {k!r}')
        if f['supported'] not in (True, False, 'partial'): fail(path, f"feature {f['name']!r}: supported must be true/false/\"partial\"")
    for p in m['entry_points']:
        if 'name' not in p or 'description' not in p: fail(path, f'entry point {p!r} needs name and description')
    vdir = os.path.basename(os.path.dirname(os.path.dirname(path)))
    if vdir.lower() != 'mc' + m['version'].lower():   # beta versions: folder MCB1.7.3, version "b1.7.3"
        fail(path, f"version {m['version']!r} does not match folder {vdir}")
    return m

def vkey(v):
    # MC1.8 < MC1.12 < MC26.3 numerically; beta folders (MCB1.7.3) sort below every release
    beta = v[2:3] in ('B', 'b')
    return (0 if beta else 1, [int(x) if x.isdigit() else 0 for x in v[3 if beta else 2:].split('.')])

versions = sorted((d for d in os.listdir(ENG) if d.startswith('MC') and os.path.isdir(os.path.join(ENG, d))),
                  key=vkey, reverse=True)
models = {v: [load(p) for p in sorted(glob.glob(os.path.join(ENG, v, '*', 'model.json')))] for v in versions}

def ul(xs): return '<ul>' + ''.join(f'<li>{e(x)}</li>' for x in xs) + '</ul>' if xs else '<p class="dim">none</p>'
SUP = {True: ('yes', 'yes'), False: ('no', 'no'), 'partial': ('partial', 'part')}

def refs_line(m):
    """coverage from <model>/java_refs.json (written by ai/engines/tools/javarefs.py), if present"""
    p = os.path.join(ENG, m['id'], 'java_refs.json')
    if not os.path.exists(p): return ''
    x = json.load(open(p))['summary']
    chk = f"{len(x['java_unresolved'])} unresolved" if x['java_checked'] else 'not checked (no ai/src)'
    return (f"<p class=\"lean\">coverage: {x['lean_refs']} Java refs of the Lean model + {x.get('direct_refs', 0)} direct Java refs · {x['mapped']} linked to C lines · "
            f"{x['none']} with no C counterpart · {x['unmapped']} unmapped · Java ranges {chk}<br>"
            f"{x['c_functions']} C functions · {x['lean_mapped']} mapped to a Lean def · {x.get('java_direct', 0)} linked directly to Java · {x['c_only']} C-only helpers</p>")

def card(m):
    feats = ''.join(f'<tr><td>{e(f["name"])}</td><td><span class="s {SUP[f["supported"]][1]}">{SUP[f["supported"]][0]}</span></td>'
                    f'<td class="dim">{e(f["note"])}</td></tr>' for f in m['features'])
    eps = ''.join(f'<li><code>{e(p["name"])}</code>: {e(p["description"])}</li>' for p in m['entry_points'])
    der = f' · derived from <code>{e(m["derived_from"])}</code>' if m['derived_from'] else ''
    st = m['status'].replace(' ', '-')
    return f"""<div class="card"><div class="hd"><h3>{e(m['name'])}</h3><span class="badge {st}">{e(m['status'])}</span></div>
<p class="lean">{e(m['id'])} · updated {e(m['updated'])}{der}</p><p>{e(m['summary'])}</p>
<h4>Blocks</h4><p>{' '.join(f'<code class="blk">{e(b)}</code>' for b in m['blocks'])}</p>
<h4>Features</h4><table><tr><th>feature</th><th>supported</th><th>note</th></tr>{feats}</table>
<h4>Limits</h4>{ul(m['limits'])}<h4>Entry points</h4><ul>{eps}</ul>
<h4>Validation</h4>{ul(m['validation'])}<h4>Java references</h4><p>{e(m['java_refs'])}</p>{refs_line(m)}
<h4>Files</h4><p class="lean">{' · '.join(e(os.path.join('ai/engines', m['id'], f)) for f in m['files'])}</p></div>"""

secs = []
for v in versions:
    body = ''.join(card(m) for m in models[v]) or '<div class="card planned"><span class="badge planned">planned</span> no model yet</div>'
    secs.append(f'<h2>Minecraft {e(v[2:])}</h2>{body}')
today = datetime.date.today().isoformat()
CSS = """
:root{--bg:#f6f7f9;--card:#fff;--fg:#1f2328;--dim:#667;--line:#d8dce2;--acc:#4c6fd8;--gold:#c99a2e;--ok:#2e8b57;--no:#b04040}
@media (prefers-color-scheme:dark){:root{--bg:#16181c;--card:#20242a;--fg:#e6e6e6;--dim:#9aa;--line:#353b44}}
body{margin:0;font:16px/1.5 system-ui,sans-serif;background:var(--bg);color:var(--fg)}main{max-width:900px;margin:0 auto;padding:28px 16px}
a{color:var(--acc)}.dim{color:var(--dim)}.lean{font-size:12px;color:var(--dim);font-family:ui-monospace,monospace}
.card{background:var(--card);border:1px solid var(--line);border-radius:10px;padding:14px 18px;margin:12px 0}.card.planned{border-style:dashed;opacity:.8}
.hd{display:flex;justify-content:space-between;align-items:center;gap:12px}.hd h3{margin:4px 0}h4{margin:14px 0 4px}
.badge{display:inline-block;padding:2px 10px;border-radius:999px;font-size:13px;font-weight:600;color:#fff;white-space:nowrap}
.badge.working{background:var(--ok)}.badge.in-progress{background:var(--gold)}.badge.planned{background:var(--dim)}
table{border-collapse:collapse;width:100%;font-size:14px}td,th{border-top:1px solid var(--line);padding:4px 6px;text-align:left;vertical-align:top}
.s{font-weight:700}.s.yes{color:var(--ok)}.s.no{color:var(--no)}.s.part{color:var(--gold)}
code.blk{display:inline-block;margin:2px;padding:1px 6px;border:1px solid var(--line);border-radius:6px;font-size:13px}
"""
page = f"""<!doctype html><html lang="en"><head><meta charset="utf-8"><meta name="viewport" content="width=device-width, initial-scale=1">
<title>Ultimate_Model: simulation engines</title><style>{CSS}</style></head><body><main>
<p><a href="index.html">← Ultimate_Model</a> · <a href="searches.html">Brute-force searches</a></p>
<h1>Simulation engines</h1>
<p>Fast engines per Minecraft version, used for brute-force searches. Each <b>model</b> is one set of simulated game
features. Engines are untrusted transcriptions of the Lean model: results count only where the Lean model re-checked
them (see each model's validation). Sources: <code>ai/engines/&lt;version&gt;/&lt;model&gt;/</code>.
<a href="engines_refs.html">Java / Lean / C reference table →</a></p>
{''.join(secs)}
<p class="lean">Generated {today} by ai/tools/make_engines_page.py from ai/engines/*/*/model.json.</p>
</main></body></html>"""
open(os.path.join(ROOT, 'docs', 'engines.html'), 'w', encoding='utf-8').write(page)
n = sum(len(x) for x in models.values())
planned = [v for v in versions if not models[v]]
print(f'docs/engines.html: {len(versions)} versions, {n} models, planned: {", ".join(planned) or "none"}')

# ---------------------------------------------------------------- reference table: Java <- Lean -> C, one column per model
import csv
cols = [(m['id'], json.load(open(os.path.join(ENG, m['id'], 'java_refs.json'))))
        for v in versions for m in models[v] if os.path.exists(os.path.join(ENG, m['id'], 'java_refs.json'))]
LORDER = ['Basic', 'Block', 'State', 'Resolver', 'HashOrder', 'Engine', 'Tick', 'Flying']
rows = {}
for mid, j in cols:
    for r in j['refs']:
        row = rows.setdefault(r['key'], {'java': f"{r['class']}:{r['lines'] or '?'}", 'path': r.get('path') or '', 'what': r.get('what', r['label']),
                                         'lean': r['lean'] or 'no Lean model (direct)', 'c': {}})
        if r['status'] == 'mapped': row['c'][mid] = ', '.join(f"{os.path.basename(f)}:{a}" + (f"-{b}" if b != a else '') for f, a, b in r['c'])
        elif r['status'] == 'none': row['c'][mid] = 'none: ' + r['why_none']
        else: row['c'][mid] = 'UNMAPPED'
def lkey(k):
    if '.lean:' not in k: return (100, 0, k)              # direct Java refs (no Lean model) after the Lean ones
    f, rest = k.split('.lean:', 1); return (LORDER.index(f) if f in LORDER else 99, int(rest.split()[0]), k)
keys = sorted(rows, key=lkey)
with open(os.path.join(ENG, 'REFERENCES.csv'), 'w', newline='', encoding='utf-8') as fh:
    w = csv.writer(fh); w.writerow(['java', 'java_file', 'what', 'lean'] + [mid for mid, _ in cols])
    for k in keys: r = rows[k]; w.writerow([r['java'], r['path'], r['what'], r['lean']] + [r['c'].get(mid, '') for mid, _ in cols])
helpers = {}
for mid, j in cols:
    for f in j['functions']:
        if f['kind'] == 'C-only': helpers.setdefault(f['c'], {'doc': f.get('doc') or '', 'c': {}})['c'][mid] = f"{os.path.basename(f['file'])}:{f['lines'][0]}"
def cell(t):
    cls = ' class="no"' if t == 'UNMAPPED' else ' class="dim"' if t.startswith('none') or not t else ''
    return f'<td{cls}>{e(t) or "&mdash;"}</td>'
hd = ''.join(f'<th>C {e(mid)}</th>' for mid, _ in cols)
trs = ''.join(f"<tr><td><code>{e(rows[k]['java'])}</code><br><span class=\"lean\">{e(rows[k]['path'])}</span></td><td>{e(rows[k]['what'])}</td>"
              f"<td class=\"lean\">{e(rows[k]['lean'])}</td>{''.join(cell(rows[k]['c'].get(mid, '')) for mid, _ in cols)}</tr>" for k in keys)
htr = ''.join(f"<tr><td><code>{e(h)}</code></td><td>{e(helpers[h]['doc'])}</td>{''.join(cell(helpers[h]['c'].get(mid, '')) for mid, _ in cols)}</tr>"
              for h in sorted(helpers))
sums = ''.join(f"<li><b>{e(mid)}</b>: {j['summary']['mapped']} of {j['summary']['lean_refs'] + j['summary'].get('direct_refs', 0)} refs linked, {j['summary']['none']} without C counterpart, "
               f"{j['summary']['unmapped']} unmapped; {j['summary']['c_only']} C-only helpers</li>" for mid, j in cols)
ref_page = f"""<!doctype html><html lang="en"><head><meta charset="utf-8"><meta name="viewport" content="width=device-width, initial-scale=1">
<title>Ultimate_Model: engine reference table</title><style>{CSS} main{{max-width:1200px}} td.no{{color:var(--no);font-weight:700}}</style></head><body><main>
<p><a href="engines.html">← Simulation engines</a></p><h1>Java / Lean / C reference table</h1>
<p>One row per Java reference of the Lean model (<code>[Class:lines]</code> in <code>ai/lean/UM</code>; Java lines = Minecraft 26.3
decompiled source, not in the repo), one column per engine model: where that model's C implements it. Built from each model's
<code>java_refs.json</code> (<code>ai/engines/tools/javarefs.py</code>); also as <code>ai/engines/REFERENCES.csv</code>.
A new model starts from its parent's map (<code>ai/engines/tools/new_model.py</code>): its column shows what still matches.</p>
<ul>{sums}</ul>
<table><tr><th>Java</th><th>what</th><th>Lean</th>{hd}</tr>{trs}</table>
<h2>C-only helpers</h2><p>No game code: box layout, state encoding, logging, run layer. Behaviour stated as hypotheses [H], checked only
by the end-to-end validations of each model.</p>
<table><tr><th>C function</th><th>behaviour [H]</th>{hd}</tr>{htr}</table>
<p class="lean">Generated {today} by ai/tools/make_engines_page.py.</p></main></body></html>"""
open(os.path.join(ROOT, 'docs', 'engines_refs.html'), 'w', encoding='utf-8').write(ref_page)
print(f'docs/engines_refs.html + ai/engines/REFERENCES.csv: {len(keys)} refs x {len(cols)} model(s), {len(helpers)} C-only helpers')
