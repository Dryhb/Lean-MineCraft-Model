#!/usr/bin/env python3
"""new_model.py VERSION MODEL --from PARENT : start ai/engines/VERSION/MODEL from an existing model.

  python3 ai/engines/tools/new_model.py MC1.12 Core_slimestone --from MC26.3/Core_slimestone

Copies the parent's C sources (c/, without build outputs), its java_refs_map.json and model.json (new id/version,
status "in progress", derived_from = PARENT, validation emptied: the copy is not validated yet), writes a stub
README.md, then runs javarefs.py on the copy so its column in the reference table exists from the start.
Then: change the C for the new game version / features, re-run
  python3 ai/engines/tools/javarefs.py ai/engines/VERSION/MODEL --annotate
(an anchor that no longer matches fails loudly: fix it in the map or mark it {"none": why}), and
  python3 ai/tools/make_engines_page.py
For another game version the Java lines differ: put that version's lines in an anchor's "show" (the table keeps the
Lean model's 26.3 lines as the row key).
"""
import datetime, json, os, shutil, subprocess, sys

ENG = os.path.abspath(os.path.join(os.path.dirname(__file__), '..'))
BUILD_OUT = {'umpinhole', 'umcases', 'umshapes', 'umflat', 'umflat_big'}


def main():
    a = sys.argv[1:]
    if len(a) != 4 or a[2] != '--from': sys.exit(__doc__)
    ver, name, parent = a[0], a[1], a[3].strip('/')
    if not ver.startswith('MC'): sys.exit('VERSION must look like MC1.12')
    src, dst = os.path.join(ENG, parent), os.path.join(ENG, ver, name)
    if not os.path.exists(os.path.join(src, 'model.json')): sys.exit(f'no model at {src}')
    if os.path.exists(dst): sys.exit(f'{dst} exists: not overwritten')
    shutil.copytree(os.path.join(src, 'c'), os.path.join(dst, 'c'), ignore=lambda d, fs: [f for f in fs if f in BUILD_OUT])
    shutil.copy(os.path.join(src, 'java_refs_map.json'), dst)
    m = json.load(open(os.path.join(src, 'model.json')))
    m.update(id=f'{ver}/{name}', version=ver[2:], status='in progress', derived_from=parent,
             updated=datetime.date.today().isoformat(),
             validation=[f'none yet: copied from {parent}, re-validate before use'])
    m['files'] = [f for f in m['files'] if not f.startswith('c/') or os.path.exists(os.path.join(dst, f))]
    json.dump(m, open(os.path.join(dst, 'model.json'), 'w'), indent=1, ensure_ascii=False)
    open(os.path.join(dst, 'model.json'), 'a').write('\n')
    open(os.path.join(dst, 'README.md'), 'w').write(
        f'# {ver} / {name}\n\nStarted {m["updated"]} from `{parent}` (ai/engines/tools/new_model.py). Status: in progress, '
        f'not validated.\nTo do: adapt the C, update model.json (blocks, features, limits, validation), re-run javarefs.py '
        f'--annotate and ai/tools/make_engines_page.py.\n')
    os.makedirs(os.path.join(ENG, ver), exist_ok=True)
    print(f'created {os.path.relpath(dst, os.path.dirname(ENG))} from {parent}')
    subprocess.run([sys.executable, os.path.join(ENG, 'tools', 'javarefs.py'), dst])


if __name__ == '__main__':
    main()
