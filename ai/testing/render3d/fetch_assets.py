#!/usr/bin/env python3
"""One-time asset fetch for render3d (needs network). Output goes to vendor/ (untrusted third-party data):
  vendor/deepslate.umd.cjs   deepslate 0.27.3 (MIT, misode)      from npm
  vendor/gl-matrix-min.js    gl-matrix 3.4.3 (MIT)               from npm
  vendor/base.json           block models/blockstates/atlas/uv of Minecraft VERSION from misode/mcmeta
                             (Minecraft assets (c) Mojang -- local viewing only, do not redistribute)
Usage: fetch_assets.py [mc_version]   (default 26.3)"""
import sys, os, io, json, tarfile, base64, re, subprocess, tempfile, urllib.request
HERE = os.path.dirname(os.path.abspath(__file__)); V = os.path.join(HERE, 'vendor')
VER = sys.argv[1] if len(sys.argv) > 1 else '26.3'
MC = 'https://raw.githubusercontent.com/misode/mcmeta/'
def get(u): return urllib.request.urlopen(urllib.request.Request(u, headers={'User-Agent': 'render3d-fetch'}), timeout=120).read()
def npm(pkg, member, out):
    with tempfile.TemporaryDirectory() as d:
        subprocess.check_call(['npm', 'pack', pkg, '--silent'], cwd=d)
        t = tarfile.open(os.path.join(d, os.listdir(d)[0])); open(os.path.join(V, out), 'wb').write(t.extractfile(member).read())
os.makedirs(V, exist_ok=True)
if not os.path.exists(os.path.join(V, 'deepslate.umd.cjs')): npm('deepslate@0.27.3', 'package/dist/deepslate.umd.cjs', 'deepslate.umd.cjs')
if not os.path.exists(os.path.join(V, 'gl-matrix-min.js')): npm('gl-matrix@3.4.3', 'package/gl-matrix-min.js', 'gl-matrix-min.js')
blocks = get(MC + VER + '-summary/blocks/data.min.json').decode()
uv = get(MC + VER + '-atlas/all/data.min.json').decode()
atlas = base64.b64encode(get(MC + VER + '-atlas/all/atlas.png')).decode()
tgz = tarfile.open(fileobj=io.BytesIO(get('https://github.com/misode/mcmeta/tarball/%s-assets-json' % VER)), mode='r:gz')
bs, md = {}, {}
for m in tgz:
    r = re.search(r'/assets/minecraft/(blockstates|models)/([a-z0-9/_]+)\.json$', m.name)
    if r and m.isfile(): (bs if r.group(1) == 'blockstates' else md)[r.group(2)] = json.load(tgz.extractfile(m))
open(os.path.join(V, 'base.json'), 'w').write('{"version":%s,"blocks":%s,"uv":%s,"blockstates":%s,"models":%s,"atlas":"data:image/png;base64,%s"}' % (
    json.dumps(VER), blocks, uv, json.dumps(bs, separators=(',', ':')), json.dumps(md, separators=(',', ':')), atlas))
print('ok', VER, len(bs), 'blockstates', len(md), 'models')
sys.path.insert(0, HERE); import textures
from PySide6.QtGui import QGuiApplication
_a = QGuiApplication.instance() or QGuiApplication(sys.argv[:1]); textures.build()   # vendor/assets.js = base + packs (textures.json)
