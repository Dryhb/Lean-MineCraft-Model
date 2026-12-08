#!/usr/bin/env python3
"""javarefs.py MODEL_DIR [--annotate] [--todo]: link a model's C engine to the decompiled Java, through the Lean model.

Chain (each link written by hand once, checked mechanically here):
  Java  ai/src/**/Class.java lines      (decompiled MC, NEVER in the repo; ranges checked when present)
   ^  every `[Class:lines]` occurrence in the Lean model ai/lean/UM/{LEAN_FILES}.lean   (key "Engine.lean:182 Class:a-b")
   |  MODEL_DIR/java_refs_map.json : key -> C anchors (hand-written, per model: the C of each model differs)
   v
  C    MODEL_DIR/c/engine/*.h lines

java_refs_map.json: {"<Lean file>:<line> <Class>:<lines>": ANCHORS, ...} where ANCHORS is a list of
  {"fn": f}                              the whole C function f
  {"fn": f, "at": s}                     the one line of f containing s ("nth": k picks the k-th match, -1 = last)
  {"fn": f, "at": s, "to": t}            from that line to the first later line containing t (inclusive)
  {"fn": f, "at": s, "until": t}         ... to the line before the first later line containing t
  {"at": s, ...}                         same, searched in the whole file (types, tables, enums)
  optional: "file" (default engine/umengine.h), "show" (Java ref to print instead of the whole occurrence, e.g. one
  of several ranges), "label" (short text, default: the Lean words before the ref)
or {"none": reason} when the Java code has no C counterpart (removed by an assumption).
A Lean ref without lines ([TrapDoorBlock neighborChanged]) is mapped as {"lines": "116-132", "c": [ANCHORS]}: the map
supplies the Java lines (checked like the others).
"_c_only": {C function: behaviour} documents each C-only helper (box layout, encoding, logging, run layer: no game code,
so no Java ref); written above it as `/* @ref C-only [H]: ... */`. [H] = stated, not proved; checked only by the
end-to-end validations (byte-identical runs vs the Lean engine).
Per-model options in the map: "_src": Java source root relative to the repo (default ai/src: the 26.3 source; e.g.
ai/Other_MC_version/src_1_12 for MC1.12); "_no_lean": true when the C engine is not a transcription of the Lean model
(another game version): C function names are then never matched to Lean defs (every function needs a "_java" ref or a
"_c_only" entry) and the Lean refs are mapped {"none": why}.
Every key must be mapped, every anchor must resolve to exactly one place, every C-only helper documented, else the tool
fails (exit 1) and writes nothing.

--annotate rewrites the comment lines (comments only, idempotent; old `/* @ref ` and `/* @java ` lines are dropped):
  /* @ref Lean: Engine.lean:158 setBlock | Java: [Level:216-262] */        above each C function with a Lean def
  /* @java [PistonMovingBlockEntity:283-285] preRemoveSideEffects (Lean Engine.lean:182) */   above a statement anchor
                                                                     (", N lines" when the anchor spans N > 1 lines)
Outputs MODEL_DIR/java_refs.json (every occurrence with its C lines; per-function table; summary for the web page).
--todo prints the unmapped keys with their Lean context (to extend the map).
"""
import glob, json, os, re, sys

ROOT = os.path.abspath(os.path.join(os.path.dirname(__file__), '..', '..', '..'))
LEAN = os.path.join(ROOT, 'ai', 'lean', 'UM')
LEAN_FILES = ['Basic', 'Block', 'State', 'Resolver', 'HashOrder', 'Engine', 'Tick', 'Flying']
SRC = os.path.join(ROOT, 'ai', 'src')
TAGS = ('/* @ref ', '/* @java ')
# C function -> Lean def, where the transcription renamed it; None = C-only (box layout, encoding, logging, run layer).
ALIASES = {
    'peq': None, 'mk': None, 'OBS': None, 'NOTE': None, 'LAMP': None, 'PISTON': None, 'HEAD': None, 'MOVING': None,
    'TRAP': None, 'toP3': None, 'inner': None, 'toIx': None, 'cmut': None, 'bucket': None, 'lput': None, 'bsStr': None,
    'uSimple': None, 'uMulti': None, 'uShape': None, 'isStickyB': 'isSticky',
    'isAirB': 'isAir', 'signalB': 'signal', 'directSignalB': 'directSignal',
    'resetSt': None, 'mix64': None, 'takeSnap': None, 'snapEq': None, 'um_classify': None, 'now': None,
}
BRACKET = re.compile(r'\[([A-Z][A-Za-z0-9]+)[: ]\s*([0-9][^\]]*)\]')   # may span lines: [PoweredBlock:19-21,\n BlockBehaviour:367-369]
DEF = re.compile(r"^(?:(?:private|partial|protected|noncomputable|@\[[^\]]*\])\s+)*(?:def|abbrev|theorem|instance|structure|inductive)\s+([A-Za-z_][\w.']*)", re.M)
LINELESS = re.compile(r'\[([A-Z][A-Za-z0-9]+)(?: ([a-z][A-Za-z]*))?\]')   # [TrapDoorBlock neighborChanged]: lines come from the map
CFN = re.compile(r'^(?:static )?(?:inline )?[A-Za-z_0-9]+ \**([a-zA-Z_0-9]+)\([^;]*\{')


def lean_refs():
    """every [Class:lines] occurrence: key, Lean file:line, class, lines (normalised), label (Lean words before it)"""
    out = []
    for f in LEAN_FILES:
        src = open(os.path.join(LEAN, f + '.lean')).read()
        for m in BRACKET.finditer(src):
            ln = src[:m.start()].count('\n') + 1
            cls, rest = m.group(1), re.sub(r'\s+', ' ', m.group(2))
            parts = [(cls, [])]
            for seg in rest.split(','):
                seg = seg.strip(); mm = re.match(r'([A-Z][A-Za-z0-9]+):\s*(.*)', seg)
                if mm: parts.append((mm.group(1), [])); seg = mm.group(2)
                if re.fullmatch(r'\d+(-\d+)?', seg): parts[-1][1].append(seg)
            line0 = src[src.rfind('\n', 0, m.start()) + 1:m.start()]
            label = re.split(r'\]|;|->|/--|--|^\s*\|', line0)[-1] if line0.strip() else ''
            if label.count(')') > label.count('('): label = label[label.rfind(')') + 1:]   # clipped "(a, b)" -> after it
            label = label.replace('(', ' ').strip(' ,.:=+-')
            for c, rs in parts:
                if not rs: continue
                lines = ','.join(rs)
                out.append({'key': f'{f}.lean:{ln} {c}:{lines}', 'lean': f'{f}.lean:{ln}', 'class': c, 'lines': lines,
                            'label': label[-60:]})
        for m in LINELESS.finditer(src):
            ln = src[:m.start()].count('\n') + 1; line0 = src[src.rfind('\n', 0, m.start()) + 1:m.start()]
            label = (m.group(2) or re.split(r'--|\|', line0)[-1].strip(' ,.:=+-()'))[-60:]
            out.append({'key': f'{f}.lean:{ln} {m.group(0)[1:-1]}', 'lean': f'{f}.lean:{ln}', 'class': m.group(1), 'lines': None,
                        'label': label})
    return out


def lean_defs():
    out = {}
    for f in LEAN_FILES:
        src = open(os.path.join(LEAN, f + '.lean')).read()
        for m in DEF.finditer(src):
            name = m.group(1).split('.')[-1]
            out.setdefault(name, f"{f}.lean:{src[:m.start()].count(chr(10)) + 1}")
    return out


def java_check(refs, src=SRC):
    idx, n = {}, {}
    for p in glob.glob(os.path.join(src, '**', '*.java'), recursive=True):
        if os.sep + 'net' + os.sep + 'minecraft' + os.sep in p or src == SRC: idx.setdefault(os.path.basename(p)[:-5], []).append(p)
    for r in refs:
        ps = idx.get(r['class'], [])
        if not idx or r['lines'] is None: r['java'] = None; continue                       # ai/src absent: unchecked
        if len(ps) != 1: r['java'] = False; r['why'] = f'{len(ps)} files named {r["class"]}.java'; continue
        if ps[0] not in n: n[ps[0]] = sum(1 for _ in open(ps[0], errors='replace'))
        rs = [tuple(map(int, (x.split('-') + [x])[:2])) for x in r['lines'].split(',')]
        r['java'] = all(1 <= a <= b <= n[ps[0]] for a, b in rs); r['path'] = os.path.relpath(ps[0], src)
        if not r['java']: r['why'] = f'range outside the {n[ps[0]]}-line file'
    return bool(idx)


def c_functions(lines):
    """name -> (start, end) 0-based inclusive: from the signature line to the line where the braces balance again
    (string / char literals and comments skipped)"""
    fns = {}
    for i, l in enumerate(lines):
        m = CFN.match(l)
        if not m: continue
        depth, j, started = 0, i, False
        while j < len(lines):
            t = re.sub(r'"(\\.|[^"\\])*"|\'(\\.|[^\'\\])*\'', '', lines[j].split('//')[0])
            t = re.sub(r'/\*.*?\*/', '', t)
            depth += t.count('{') - t.count('}'); started = started or '{' in t
            if started and depth <= 0: break
            j += 1
        fns.setdefault(m.group(1), (i, j))
    return fns

def find(lines, lo, hi, s, nth=None, what=''):
    hits = [i for i in range(lo, hi + 1) if s in lines[i]]
    if nth is None:
        if len(hits) != 1: raise ValueError(f'{what}: "{s}" matches {len(hits)} lines (need 1; use "nth")')
        return hits[0]
    if not hits or not -len(hits) <= nth < len(hits): raise ValueError(f'{what}: "{s}" has {len(hits)} matches, nth {nth}')
    return hits[nth]


def resolve(a, files, what):
    """anchor -> (file, start, end) 0-based inclusive, on the comment-stripped files"""
    fn = a.get('file', 'engine/umengine.h')
    if fn not in files: raise ValueError(f'{what}: no file {fn}')
    lines, fns = files[fn]
    lo, hi = 0, len(lines) - 1
    if 'fn' in a:
        if a['fn'] not in fns: raise ValueError(f'{what}: no C function {a["fn"]}')
        lo, hi = fns[a['fn']]
        if 'at' not in a: return fn, lo, hi
    i = find(lines, lo, hi, a['at'], a.get('nth'), what)
    if 'to' in a: return fn, i, find(lines, i + 1, hi, a['to'], 0, what)
    if 'until' in a: return fn, i, find(lines, i + 1, hi, a['until'], 0, what) - 1
    return fn, i, i


def main():
    args = [a for a in sys.argv[1:] if not a.startswith('--')]
    if len(args) != 1: sys.exit(__doc__)
    mdir = os.path.abspath(args[0]); annotate = '--annotate' in sys.argv
    refs = lean_refs(); defs = lean_defs()
    mp = json.load(open(os.path.join(mdir, 'java_refs_map.json'))) if os.path.exists(os.path.join(mdir, 'java_refs_map.json')) else {}
    for r in refs:
        m = mp.get(r['key'])
        if isinstance(m, dict) and 'c' in m:                      # {"lines": "116-132", "c": [anchors]}
            if r['lines'] is None: r['lines'] = m['lines']
            mp[r['key']] = m['c']
    for j in mp.get('_java', []):                                # direct Java refs: C code the Lean model does not cover
        key = f"java {j['java']} {j['label']}"
        cls, _, lines = j['java'].partition(':')
        refs.append({'key': key, 'lean': None, 'class': cls, 'lines': lines, 'label': j['label']}); mp[key] = j['c']
    src = os.path.join(ROOT, mp['_src']) if '_src' in mp else SRC
    nolean = bool(mp.get('_no_lean'))
    if nolean: defs = {}
    checked = java_check([r for r in refs if not nolean or r['lean'] is None], src)   # Lean refs cite 26.3: not checked against another version
    honly = mp.get('_c_only', {})                                 # C-only helper -> documented [H] behaviour
    keys = {r['key'] for r in refs}
    errs = [f'map key not a Lean occurrence: {k}' for k in mp if k not in keys and not k.startswith(('_', 'java '))]
    files = {}
    for cf in sorted(glob.glob(os.path.join(mdir, 'c', 'engine', '*.h'))):
        lines = [l for l in open(cf).read().split('\n') if not l.lstrip().startswith(TAGS)]
        files[os.path.relpath(cf, os.path.join(mdir, 'c'))] = (lines, c_functions(lines))
    whole, stmt = {}, {}                       # (file, fn start) -> [ref]; (file, line) -> [(ref, end)]
    javafn = set()                             # (file, fn start) of functions mapped whole by a direct Java ref
    fnstart = {(f, v[0]): k for f, (_, fns) in files.items() for k, v in fns.items()}
    for r in refs:
        m = mp.get(r['key'])
        if m is None: r['status'] = 'unmapped'; continue
        if isinstance(m, dict): r['status'] = 'none'; r['why_none'] = m['none']; continue
        if r['lines'] is None: errs.append(f"{r['key']}: Lean gives no Java lines: map it as {{\"lines\": ..., \"c\": [...]}}"); continue
        r['status'] = 'mapped'; r['c'] = []
        for a in m:
            try: f, s, e = resolve(a, files, r['key'])
            except ValueError as x: errs.append(str(x)); continue
            r['c'].append([f, s, e]); show = a.get('show', f"{r['class']}:{r['lines']}")
            item = (show, a.get('label', r['label']), r['lean'])
            if 'label' in a: r.setdefault('what', a['label'])
            if 'fn' in a and 'at' not in a:
                whole.setdefault((f, s), []).append(item)
                if r['lean'] is None: javafn.add((f, s))
            else: stmt.setdefault((f, s), []).append((item, e))
    def kind(f, c, start):
        ln = c if nolean else ALIASES.get(c, c)
        if ln and ln in defs: return 'lean'
        if (f, start) in javafn: return 'java'
        return 'C-only' if c in honly or (c in ALIASES and not nolean) else 'unmapped'
    kinds = {(f, c): kind(f, c, v[0]) for f, (_, fns) in files.items() for c, v in fns.items()}
    conly = {c for (f, c), k in kinds.items() if k == 'C-only'}
    errs += [f'C-only helper {c} has no documented behaviour in "_c_only"' for c in sorted(conly - set(honly))]
    errs += [f'"_c_only" names {c}, which is not a C-only function' for c in sorted(set(honly) - conly)]
    errs += [f'C function {c} ({f}) is neither a Lean def, nor mapped by a "_java" ref, nor documented in "_c_only"'
             for (f, c), k in sorted(kinds.items()) if k == 'unmapped']
    # write: compute final positions (insertions before each annotated line), then the comments
    out = {}
    for f, (lines, fns) in files.items():
        ins = {}
        for i, l in enumerate(lines):
            m = CFN.match(l); c = m.group(1) if m else None
            if c and fnstart.get((f, i)) == c:
                ln = c if nolean else ALIASES.get(c, c); d = defs.get(ln) if ln else None
                if d:
                    js = ' '.join(dict.fromkeys(f'[{x[0]}]' for x in whole.get((f, i), [])))
                    fe = fns[c][1]
                    if not js: js = 'per statement below' if any(f == g and i < t <= fe for g, t in stmt) else 'no ref in Lean'
                    ins.setdefault(i, []).append(f'/* @ref Lean: {d} {ln} | Java: {js} */')
                elif kinds[(f, c)] == 'java':
                    js = ' '.join(dict.fromkeys(f'[{x[0]}]' for x in whole.get((f, i), [])))
                    ins.setdefault(i, []).append(f'/* @ref Java: {js} (no Lean model: linked directly) */')
                elif c in honly:
                    ins.setdefault(i, []).append(f'/* @ref C-only [H]: {honly[c]} */'.replace('*/ */', '* / */'))
            for item, e in stmt.get((f, i), []):
                ins.setdefault(i, []).append((item, e))
        pos, k = [], 0
        for i in range(len(lines)): k += len(ins.get(i, [])); pos.append(i + k)      # final 0-based line of original i
        res = []
        for i, l in enumerate(lines):
            ind = re.match(r'\s*', l).group(0)
            for x in ins.get(i, []):
                if isinstance(x, str): res.append(x); continue
                (show, label, lean), e = x; n = pos[e] - pos[i] + 1
                src = f'Lean {lean}' if lean else 'direct'
                res.append(f'{ind}/* @java [{show}]{" " + label if label else ""} ({src}{f", {n} lines" if n > 1 else ""}) */')
            res.append(l)
        out[f] = (res, pos)
    for r in refs:
        if r.get('c'): r['c'] = [[f, out[f][1][s] + 1, out[f][1][e] + 1] for f, s, e in r['c']]
    fnrows = []
    for f, (lines, fns) in files.items():
        for c, (s, e) in sorted(fns.items(), key=lambda kv: kv[1]):
            ln = c if nolean else ALIASES.get(c, c); d = defs.get(ln) if ln else None
            fnrows.append({'c': c, 'file': f, 'lines': [out[f][1][s] + 1, out[f][1][e] + 1], 'lean': f'{d} {ln}' if d else None,
                           'kind': kinds[(f, c)], 'doc': honly.get(c)})
    if annotate and not errs:
        for f, (res, _) in out.items():
            p = os.path.join(mdir, 'c', f); old = open(p).read()
            if '\n'.join(res) != old: open(p, 'w').write('\n'.join(res))
    st = {k: sum(1 for r in refs if r['status'] == k) for k in ('mapped', 'none', 'unmapped')}
    summ = {'lean_refs': sum(r['lean'] is not None for r in refs), 'direct_refs': sum(r['lean'] is None for r in refs), **st, 'java_checked': checked,
            'java_unresolved': [f"{r['key']}: {r.get('why', '')}" for r in refs if r.get('java') is False],
            'c_functions': len(fnrows), 'lean_mapped': sum(r['kind'] == 'lean' for r in fnrows), 'java_direct': sum(r['kind'] == 'java' for r in fnrows),
            'c_only': sum(r['kind'] == 'C-only' for r in fnrows), 'unmapped_functions': [r['c'] for r in fnrows if r['kind'] == 'unmapped'],
            'errors': errs}
    json.dump({'summary': summ, 'refs': refs, 'functions': fnrows}, open(os.path.join(mdir, 'java_refs.json'), 'w'), indent=1)
    print(f"javarefs: {summ['lean_refs']} Lean refs + {summ['direct_refs']} direct: {st['mapped']} -> C lines, {st['none']} no C counterpart, {st['unmapped']} unmapped; "
          f"{summ['c_functions']} C functions ({summ['lean_mapped']} Lean, {summ['java_direct']} direct Java, {summ['c_only']} C-only, {len(summ['unmapped_functions'])} unmapped); "
          f"Java ranges " + (f"{len(summ['java_unresolved'])} unresolved" if checked else 'UNCHECKED (no ai/src)') +
          (f"; {len(errs)} ERRORS (nothing written)" if errs and annotate else f"; {len(errs)} errors" if errs else ''))
    for x in errs + summ['java_unresolved']: print('  ', x)
    if '--todo' in sys.argv:
        for r in refs:
            if r['status'] == 'unmapped': print(f"  TODO {r['key']}  | {r['label']}")
    sys.exit(1 if errs or summ['unmapped_functions'] else 0)


if __name__ == '__main__':
    main()
