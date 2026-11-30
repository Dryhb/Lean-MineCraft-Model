#!/usr/bin/env python3
"""Build the proof-review data from the Lean sources (run again after the Lean files change).

  python3 testing/review/extract.py          # cards.json + defs.json (fast, pure Python)
  python3 testing/review/extract.py --sim    # also regenerate sims.json by running the Lean simulator

data/cards.json : one card per theorem of lean/UM/ModelFacts*.lean and of every *.lean under the folders listed in
                  review/folders.json (added with the review's 'Add Lean folder...' button; id = full Lean name)
data/defs.json  : ONE lookup table of every declaration of lean/UM (+ constructors, structure fields), with the
                  plain-English meanings of english.json merged in; cards only store keys into this table.
data/sims.json  : simulator frames (trace.json format) for every closed world term used by a card, plus demos.json.
"""
import os, re, sys, json, subprocess, hashlib

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(os.path.dirname(HERE))
LEAN = os.path.join(ROOT, 'lean')
DATA = os.path.join(HERE, 'data')
def _fact_files():
    """lean/UM/ModelFacts.lean, ModelFacts2.lean, ... (any new ModelFactsN.lean is picked up automatically)."""
    fs = [f for f in os.listdir(os.path.join(LEAN, 'UM')) if re.fullmatch(r'ModelFacts\d*\.lean', f)]
    return sorted(fs, key=lambda f: int(re.sub(r'\D', '', f) or 1))
FACT_FILES = _fact_files()
FOLDERS = os.path.join(HERE, 'folders.json')     # {"lean_folders": ["/abs/dir", ...]}
ROUND = {'ModelFacts.lean': '1 Round 1 (basic behaviour)', 'ModelFacts2.lean': '2 Round 2 (geometry)',
         'ModelFacts3.lean': '3 Round 3 (cones, K & L)', 'ModelFacts4.lean': '4 Conservation (fact 42)',
         'ModelFacts5.lean': '5 Lifetime & busy (26, 28)', 'ModelFacts6.lean': '6 Best 10 (speed bounds)',
         'ModelFacts7.lean': '7 Busy rule per cell'}
SKIP = {'FactsEval.lean', 'TestMain.lean', 'SchedMain.lean', 'Check.lean', 'ReviewExport.lean'}
FACT_RE = re.compile(r'^[fghcb]\d+[a-z]?_')
DECL_RE = re.compile(r"^(?:@\[[^\]]*\]\s*)?(?:(?:private|protected|noncomputable|partial|unsafe)\s+)*"
                     r"(def|abbrev|theorem|lemma|structure|inductive|class|instance|opaque|axiom)\s+([^\s(:{\[⦃]+)")
TOP_RE = re.compile(r"^(?:/--|/-!|/-|@\[|def |abbrev |theorem |lemma |structure |inductive |class |instance |opaque |axiom |"
                    r"private |protected |noncomputable |partial |namespace |end |section|open |set_option |#|mutual|variable|macro|syntax|local |attribute )")
IDENT_RE = re.compile(r"[A-Za-z_α-ωΑ-Ω][A-Za-z0-9_'!?₀-₉α-ω]*(?:\.[A-Za-z_][A-Za-z0-9_'!?]*)*")


def extra_dirs():
    try: return [d for d in json.load(open(FOLDERS, encoding='utf-8')).get('lean_folders', []) if os.path.isdir(d)]
    except (OSError, ValueError): return []


def extra_files():
    """[(path, label)]: every *.lean under the review/folders.json folders (not the lean/UM/ModelFacts files), label = folder name."""
    main = {os.path.join(LEAN, 'UM', f) for f in FACT_FILES}
    out, seen = [], set()
    for root in extra_dirs():
        for d, dirs, fs in os.walk(root):
            dirs[:] = sorted(x for x in dirs if not x.startswith('.'))      # skips .lake and other hidden folders
            for f in sorted(fs):
                p = os.path.abspath(os.path.join(d, f))
                if f.endswith('.lean') and f not in SKIP and p not in main and p not in seen:
                    seen.add(p); out.append((p, os.path.basename(os.path.normpath(root))))
    return out


def rel_of(path):
    return os.path.relpath(path, LEAN) if path.startswith(LEAN + os.sep) else os.path.abspath(path)


def lean_files():
    out = []
    for d, _, fs in os.walk(os.path.join(LEAN, 'UM')):
        out += [os.path.join(d, f) for f in sorted(fs) if f.endswith('.lean') and f not in SKIP]
    return sorted(out)


def strip_comments(s):
    s = re.sub(r'/-.*?-/', ' ', s, flags=re.S)
    return re.sub(r'--[^\n]*', '', s)


def clean_doc(d):
    d = re.sub(r'^\s*/--|-/\s*$', '', d.strip()).strip()
    return re.sub(r'[ \t]*\n[ \t]*', ' ', d)


def scan(path):
    """-> list of decls {name, kind, ns, line, end, doc, text, opens} of one file (namespace tracking, docstrings)."""
    L = open(path, encoding='utf-8').read().split('\n')
    rel = rel_of(path)
    ns, opens, decls, i = [], [], [], 0
    doc = None
    while i < len(L):
        ln = L[i]
        if ln.startswith('/--'):
            j = i
            while '-/' not in L[j]: j += 1
            doc = '\n'.join(L[i:j + 1]); i = j + 1; continue
        if ln.startswith('/-'):
            j = i
            while '-/' not in L[j]: j += 1
            i = j + 1; doc = None; continue
        m = re.match(r'namespace\s+(\S+)', ln)
        if m: ns.append(('n', m.group(1))); i += 1; continue
        if re.match(r'(section|mutual)\b', ln): ns.append(('s', '')); i += 1; continue
        if re.match(r'end\b', ln):
            if ns: ns.pop()
            i += 1; continue
        m = re.match(r'open\s+(.*?)(\s+in)?\s*$', ln)
        if m and not m.group(2): opens += m.group(1).split(); i += 1; continue
        m = DECL_RE.match(ln)
        if m:
            kind, name = m.groups()
            j = i + 1
            while j < len(L) and not TOP_RE.match(L[j]) and not (L[j].strip() == '' and j + 1 < len(L) and TOP_RE.match(L[j + 1] or 'x')):
                j += 1
            while j > i + 1 and L[j - 1].strip() == '': j -= 1
            prefix = '.'.join(x for k, x in ns if k == 'n' and x)
            full = name if name.startswith('_root_') else ((prefix + '.' if prefix else '') + name)
            text = '\n'.join(L[i:j])
            decls.append({'name': full.replace('_root_.', ''), 'kind': kind, 'ns': prefix, 'file': rel, 'line': i + 1,
                          'doc': clean_doc(doc) if doc else '', 'text': text, 'opens': list(opens)})
            # constructors / fields
            if kind in ('inductive', 'structure', 'class'):
                parent = decls[-1]['name']
                for k in range(i, j):
                    code = L[k].split('--', 1)[0]
                    cdoc = L[k].split('--', 1)[1].strip() if '--' in L[k] else ''
                    if kind == 'inductive':
                        names = [(n, a) for n, a in re.findall(r"\|\s*([A-Za-z_][\w']*)([^|]*)", code)]
                    else:
                        cm = re.match(r"\s{2}([a-z_][\w']*)\s*:\s*(.*)", code) if k > i else None
                        names = [(cm.group(1), cm.group(2))] if cm else []
                    for n, a in names:
                        decls.append({'name': parent + '.' + n, 'kind': 'ctor' if kind == 'inductive' else 'field', 'ns': prefix,
                                      'file': rel, 'line': k + 1, 'doc': cdoc, 'text': (n + ' ' + a).strip(), 'opens': []})
            doc = None; i = j; continue
        if ln.strip(): doc = None
        i += 1
    return decls


def signature(text, kind):
    """Statement part of a declaration (up to `:= by` / `:=` / `where`), at most 12 lines."""
    t = strip_comments(text)
    if kind in ('ctor', 'field'): return text
    m = re.search(r':=\s*by\b|:=|\bwhere\b', t)
    s = (t[:m.start()] if m else t).rstrip()
    lines = [l for l in s.split('\n') if l.strip()]
    return '\n'.join(lines[:12]) + ('\n  ...' if len(lines) > 12 else '')


DIRS = {'down': '−y', 'up': '+y', 'north': '−z', 'south': '+z', 'west': '−x', 'east': '+x'}


def auto_en(k):
    """Rule-based meanings for enum constructors (so they need no hand-written entry)."""
    t, _, n = k.rpartition('.')
    if t == 'UM.Dir': return 'Direction %s (%s).' % (n, DIRS.get(n, ''))
    if t == 'UM.BType': return 'Block type %s (the block without its properties).' % n
    if t == 'UM.Instr': return 'Note-block instrument %s.' % n
    if t == 'UM.Site': return 'Log tag: the engine code site that wrote a cell (%s).' % n
    return {}


def build():
    files = lean_files() + [p for p, _ in extra_files()]
    decls = []
    for f in files:
        decls += scan(f)
    table = {}
    for d in decls:
        if d['name'] not in table:
            table[d['name']] = d
    english = json.load(open(os.path.join(HERE, 'english.json'), encoding='utf-8'))
    for k in english:
        if k.startswith('_'): continue
        if k not in table:   # core Lean / tactic / concept entries
            table[k] = {'name': k, 'kind': 'concept', 'ns': '', 'file': '', 'line': 0, 'doc': '', 'text': '', 'opens': []}
    short = {}
    for k in table:
        short.setdefault(k.split('.')[-1], []).append(k)

    def resolve(tok, ns, opens):
        tok = tok.lstrip('@')
        pref = []
        parts = ns.split('.') if ns else []
        for n in range(len(parts), 0, -1): pref.append('.'.join(parts[:n]))
        pref += opens + ['UM', '']
        for p in pref:
            k = (p + '.' + tok) if p else tok
            if k in table: return k
        return None

    def refs(text, ns, opens, own, tokmap=None):
        t = strip_comments(text)
        out = []
        tm = tokmap if tokmap is not None else {}
        cur = ['']
        def add(k):
            if k and cur[0] and cur[0] not in tm: tm[cur[0]] = k
            if k and k != own and k not in out: out.append(k)
        for m in re.finditer(r'(?<![\w.\'])\.([a-z][A-Za-z0-9_]*)', t):   # `.east`, `.piston` constructors
            cur[0] = m.group(1)
            cs = short.get(m.group(1), [])
            hit = [k for k in cs if table[k]['kind'] == 'ctor'] or [k for k in cs if table[k]['kind'] == 'field']
            hit.sort(key=lambda k: (not k.startswith(('UM.BE.', 'UM.St.', 'UM.Pos.', 'UM.BS.', 'UM.Dir.')), k))
            if hit: add(hit[0])
        for m in IDENT_RE.finditer(t):
            tok = m.group(0)
            if m.start() > 0 and t[m.start() - 1] == '.': continue
            cur[0] = tok
            k = resolve(tok, ns, opens)
            if k: add(k); continue
            comps = tok.split('.')
            cur[0] = comps[0]
            k = resolve(comps[0], ns, opens)
            if k: add(k)
            for c in comps[1:]:            # `s.world`, `h.toInv` : fields / dotted functions
                cur[0] = c
                cands = [x for x in short.get(c, []) if table[x]['kind'] in ('field', 'def', 'theorem', 'abbrev', 'structure')]
                if len(cands) == 1 or (cands and table[cands[0]]['kind'] == 'field'): add(cands[0])
        for w in re.findall(r'\b(decide|omega|simp|rfl|Classical\.byContradiction|native_decide)\b', t):
            cur[0] = w
            if w in table: add(w)
        return out

    # ---- cards
    cards = []
    srcs = [(os.path.join(LEAN, 'UM', f), ROUND.get(f, '%d %s' % (int(re.sub(r'\D', '', f) or 1), f[:-5]))) for f in FACT_FILES]
    srcs += [(p, 'X ' + lab) for p, lab in extra_files()]      # extra folders: the same rules, folder = 'X <folder name>'
    seen = set()
    for path, base in srcs:
        for d in scan(path):
            if d['kind'] not in ('theorem', 'lemma') or d['name'] in seen: continue
            seen.add(d['name'])
            short_name = d['name'].split('.')[-1]
            fact = bool(FACT_RE.match(short_name))
            cards.append({'id': d['name'], 'short': short_name, 'file': d['file'], 'line': d['line'],
                          'folder': base + ('' if fact else ' / helpers'),
                          'hash': hashlib.sha1(re.sub(r'\s+', ' ', d['text']).strip().encode()).hexdigest()[:16], 'kind': 'fact' if fact else 'helper',
                          'doc': d['doc'], 'statement': signature(d['text'], 'theorem'), 'proof': d['text'],
                          'ns': d['ns'], 'opens': d['opens']})
            tm = {}
            ticks = ' '.join(re.findall(r'`([^`]+)`', d['doc']))    # in prose, only `code` spans are symbols
            st = refs(ticks + '\n' + cards[-1]['statement'], d['ns'], d['opens'], d['name'], tm)
            pr = [k for k in refs(d['text'], d['ns'], d['opens'], d['name'], tm) if k not in st]
            cards[-1].update(defs=st, defs_proof=pr, tokmap=tm)
    used = {k for c in cards for k in c['defs'] + c['defs_proof']}
    # second level: defs referenced by those defs' statements (so the symbols of a definition are explained too)
    defs = {}
    for k in sorted(used):
        d = table[k]
        e = english.get(k, {}) or auto_en(k)
        if isinstance(e, str): e = {'en': e}
        defs[k] = {'name': k, 'kind': d['kind'], 'file': d['file'], 'line': d['line'], 'doc': d['doc'],
                   'sig': signature(d['text'], d['kind']), 'en': e.get('en', ''), 'source': d['text'] if len(d['text']) < 6000 else d['text'][:6000] + '\n...'}
    os.makedirs(DATA, exist_ok=True)
    json.dump(cards, open(os.path.join(DATA, 'cards.json'), 'w'), indent=1, ensure_ascii=False)
    json.dump(defs, open(os.path.join(DATA, 'defs.json'), 'w'), indent=1, ensure_ascii=False)
    missing = sorted(k for k in defs if not defs[k]['en'])
    print('%d cards (%d facts), %d definitions referenced, %d without plain-English entry' %
          (len(cards), sum(c['kind'] == 'fact' for c in cards), len(defs), len(missing)))
    return cards, table


# ---------------------------------------------------------------- simulator

def world_defs(table):
    """World functions of the facts files (defs whose type is `St`, plus runW / runCase / St.ofList) -> (name, params)."""
    out = {}
    for k, d in table.items():
        if d['kind'] != 'def' or not (d['file'].startswith('UM/ModelFacts') or k == 'UM.Facts.runW'): continue
        t = strip_comments(d['text']).replace('\n', ' ')
        m = re.match(r'def\s+\S+\s*', t)
        i, params = m.end(), []
        while i < len(t) and t[i] in '({':           # balanced binder groups
            dep, j = 0, i
            while j < len(t):
                dep += {'(': 1, '{': 1, ')': -1, '}': -1}.get(t[j], 0)
                if dep == 0: break
                j += 1
            g = t[i + 1:j]
            if t[i] == '(' and ':' in g: params += g.split(':')[0].split()
            i = j + 1
            while i < len(t) and t[i] == ' ': i += 1
        if re.match(r':\s*St\s*:=', t[i:]):
            out[k.split('.')[-1]] = (k, params)
    out['St.ofList'] = ('UM.St.ofList', ['l'])
    return out


def split_args(s, n):
    """First n Lean argument tokens of s (atoms or balanced (...) groups) -> list or None."""
    args, i = [], 0
    while len(args) < n:
        while i < len(s) and s[i] in ' \t\n': i += 1
        if i >= len(s) or s[i] in '),∧∨=≠<≤:]': return None
        if s[i] in '([':
            dep, j = 0, i
            while j < len(s):
                dep += {'(': 1, ')': -1, '[': 1, ']': -1}.get(s[j], 0)
                if dep == 0: break
                j += 1
            args.append(s[i:j + 1]); i = j + 1
        else:
            m = re.match(r"[^\s()\[\],]+", s[i:]); args.append(m.group(0)); i += m.end()
    return args


CLOSED = re.compile(r"^(-?\d+|true|false|\.[a-zA-Z]+|o|\((?:[^()]|\([^()]*\))*\))$")


def scenarios(cards, table):
    W = world_defs(table)
    known = {k.split('.')[-1] for k, d in table.items() if d['kind'] == 'def' and d['file'].startswith('UM/ModelFacts')}
    def closed(x):
        if x[0] in '([': return not re.search(r"\b(h\w*|s|p|q|v|k|n|t|x|y|z|i|fun)\b", x)
        if CLOSED.match(x): return True
        return x in known
    sc = {}          # key -> {fn, args, K, cards, opens, ns}
    pat = re.compile(r"(?<![\w.'])(%s)(?![\w'])" % '|'.join(map(re.escape, sorted(W, key=len, reverse=True))))
    for c in cards:
        body = strip_comments(c['proof'])
        rng = [int(x) - 1 for x in re.findall(r'List\.range (\d+)\)\.all', body)]
        for m in pat.finditer(body):
            full, params = W[m.group(1)]
            a = split_args(body[m.end():], len(params))
            if a is None: continue
            tick = bool(params) and params[-1] == 'k'
            fixed = a[:-1] if tick else a
            if not all(closed(x) for x in fixed): continue
            if not tick: K = 0
            elif a[-1].isdigit(): K = int(a[-1])
            elif rng and re.fullmatch(r"[a-z]\w*", a[-1]): K = max(rng)
            else: continue
            key = m.group(1) + (' ' + ' '.join(fixed) if fixed else '')
            e = sc.setdefault(key, {'fn': full, 'args': fixed, 'tick': tick, 'K': 0, 'cards': [], 'ns': c['ns'], 'opens': c['opens']})
            e['K'] = max(e['K'], K)
            if c['id'] not in e['cards']: e['cards'].append(c['id'])
    return sc


def gen_lean(sc, demos):
    head = ['import UM.TestMain'] + ['import UM.' + f[:-5] for f in FACT_FILES] + [
        'open UM', '', 'namespace UMReview',
        'def scan0 (s : St) : List Pos := Id.run do',
        '  let mut r := []',
        '  for i in List.range 41 do',
        '    for j in List.range 25 do',
        '      for k in List.range 25 do',
        '        let p : Pos := ⟨(i : Int) - 16, (j : Int) - 12, (k : Int) - 12⟩',
        '        if !(s.get p).isAir then r := p :: r',
        '  pure r',
        'def scanB (s : St) (a b : Pos) : List Pos := Id.run do',
        '  let mut r := []',
        '  for i in List.range ((b.x - a.x).toNat + 1) do',
        '    for j in List.range ((b.y - a.y).toNat + 1) do',
        '      for k in List.range ((b.z - a.z).toNat + 1) do',
        '        let p : Pos := ⟨a.x + (i : Int), a.y + (j : Int), a.z + (k : Int)⟩',
        '        if !(s.get p).isAir then r := p :: r',
        '  pure r',
        '/-- cells to show: non-air cells near the origin and near every written cell, plus the written cells -/',
        'def cands (s0 sK : St) : List Pos :=',
        '  let w := sK.log.filterMap fun e => match e with | .write p _ _ _ => some p | _ => none',
        '  let far := match w with',
        '    | [] => []',
        '    | h :: _ =>',
        '      let f (g : Int → Int → Int) (c : Pos → Int) := w.foldl (fun a p => g a (c p)) (c h)',
        '      if f max (·.x) - f min (·.x) > 40 || f max (·.y) - f min (·.y) > 40 || f max (·.z) - f min (·.z) > 40 then []',
        '      else scanB s0 ⟨f min (·.x) - 4, f min (·.y) - 4, f min (·.z) - 4⟩ ⟨f max (·.x) + 4, f max (·.y) + 4, f max (·.z) + 4⟩',
        '  (scan0 s0 ++ far ++ w).eraseDups',
        'def frame (t : Nat) (s : St) (cs : List Pos) : String :=',
        '  tickJs t s.oos ((cs.map fun p => (p, s.get p)).filter (!·.2.isAir))',
        'def emit (id : String) (f : Nat → St) (K : Nat) : IO Unit := do',
        '  let cs := cands (f 0) (f K)',
        '  for t in List.range (K + 1) do IO.println (id ++ "\\t" ++ frame t (f t) cs)',
        'end UMReview', '']
    body = []
    for key, e in sc.items():
        opens = ' '.join(dict.fromkeys(['UM'] + ([e['ns']] if e['ns'] else []) + e['opens']))
        args = ' '.join(e['args'])
        f = ('fun k => %s %s k' % (e['fn'], args)) if e['tick'] else ('fun _ => %s %s' % (e['fn'], args))
        body.append('open %s in\n#eval UMReview.emit %s (%s) %d' % (opens, json.dumps(key), f, e['K'] if e['tick'] else 0))
    for d in demos:
        if 'use' in d: continue
        opens = 'UM UM.Facts ' + d.get('opens', '')
        f = 'fun k => UM.Facts.runW (%s) (%s) k' % (d['world'], d.get('pre', 'pure ()'))
        body.append('open %s in\n#eval UMReview.emit %s (%s) %d' % (opens, json.dumps('demo: ' + d['label']), f, d['ticks']))
    return '\n'.join(head + body) + '\n'


def run_sims(cards, table):
    sc = scenarios(cards, table)
    demos = json.load(open(os.path.join(HERE, 'demos.json'), encoding='utf-8'))
    src = os.path.join(LEAN, 'UM', 'ReviewExport.lean')
    open(src, 'w').write(gen_lean(sc, demos))
    demos_w = [d for d in demos if 'use' not in d]
    print('%d world scenarios + %d demos; running the Lean simulator (memory capped)...' % (len(sc), len(demos_w)))
    cmd = ['systemd-run', '--user', '--scope', '-q', '-p', 'MemoryMax=12G', '-p', 'MemorySwapMax=0', 'timeout', '1800',
           'lake', 'env', 'lean', 'UM/ReviewExport.lean']
    p = subprocess.run(cmd, cwd=LEAN, capture_output=True, text=True)
    frames = {}
    errs = []
    for ln in p.stdout.split('\n'):
        if '\t' in ln and ln.lstrip().startswith('"') is False and ln.split('\t', 1)[1].startswith('{'):
            k, js = ln.split('\t', 1); frames.setdefault(k, []).append(json.loads(js))
        elif 'error' in ln:
            errs.append(ln)
    out = {}
    for key, e in sc.items():
        if key in frames:
            out[key] = {'label': key, 'cards': e['cards'], 'frames': frames[key]}
    for d in demos:
        if 'use' in d:     # reuse an existing simulation as an illustration of a general theorem
            if d['use'] in out:
                out[d['use']].setdefault('illustrates', []).extend(c for c in d['cards'] if c not in out[d['use']]['cards'])
            else:
                print('   demo reuse: no scenario', d['use'])
            continue
        key = 'demo: ' + d['label']
        if key in frames:
            out[key] = {'label': key, 'cards': [], 'illustrates': d['cards'], 'frames': frames[key], 'note': d.get('note', '')}
    json.dump(out, open(os.path.join(DATA, 'sims.json'), 'w'), ensure_ascii=False)
    print('%d scenarios exported, %d failed (exit %d)' % (len(out), len(sc) + len(demos_w) - len(out), p.returncode))
    if p.returncode: print(p.stdout[-3000:], p.stderr[-2000:])
    for e in errs[:20]: print('  ', e)
    return out


if __name__ == '__main__':
    cards, table = build()
    if '--sim' in sys.argv: run_sims(cards, table)
    elif '--scen' in sys.argv:
        for k, e in scenarios(cards, table).items(): print(k, e['K'], e['cards'])
