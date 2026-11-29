"""Minimal NBT reader/writer (gzip). Compounds -> dict, lists -> list, long arrays -> list[int].
Writer needs explicit types: use T(tag_id, value) wrappers via the helpers below."""
import gzip, struct, io

END, BYTE, SHORT, INT, LONG, FLOAT, DOUBLE, BARR, STR, LIST, COMP, IARR, LARR = range(13)
_F = {BYTE: '>b', SHORT: '>h', INT: '>i', LONG: '>q', FLOAT: '>f', DOUBLE: '>d'}

def _rd(f, t):
    if t in _F:
        n = struct.calcsize(_F[t]); return struct.unpack(_F[t], f.read(n))[0]
    if t == STR:
        return f.read(struct.unpack('>H', f.read(2))[0]).decode('utf-8', 'replace')
    if t == BARR:
        return list(f.read(struct.unpack('>i', f.read(4))[0]))
    if t in (IARR, LARR):
        n = struct.unpack('>i', f.read(4))[0]; c = 'i' if t == IARR else 'q'
        return list(struct.unpack('>%d%s' % (n, c), f.read(n * (4 if t == IARR else 8))))
    if t == LIST:
        et = f.read(1)[0]; n = struct.unpack('>i', f.read(4))[0]
        return [_rd(f, et) for _ in range(n)]
    if t == COMP:
        d = {}
        while True:
            tt = f.read(1)[0]
            if tt == END: return d
            k = _rd(f, STR); d[k] = _rd(f, tt)
    raise ValueError('bad tag %d' % t)

def load(path):
    data = open(path, 'rb').read()
    if data[:2] == b'\x1f\x8b': data = gzip.decompress(data)
    f = io.BytesIO(data); t = f.read(1)[0]; _rd(f, STR)
    return _rd(f, t)

# ---- writer: values are (tag, value) pairs; compound = dict of name -> (tag, value); list = (LIST, (elemtag, [vals]))
def _wr(o, t, v):
    if t in _F: o.append(struct.pack(_F[t], v))
    elif t == STR:
        b = v.encode(); o.append(struct.pack('>H', len(b)) + b)
    elif t == LARR: o.append(struct.pack('>i', len(v)) + struct.pack('>%dq' % len(v), *v))
    elif t == LIST:
        et, items = v; o.append(bytes([et]) + struct.pack('>i', len(items)))
        for i in items: _wr(o, et, i)
    elif t == COMP:
        for k, (tt, vv) in v.items():
            o.append(bytes([tt])); _wr(o, STR, k); _wr(o, tt, vv)
        o.append(b'\0')
    else: raise ValueError(t)

def dump(path, root, name=''):
    o = [bytes([COMP])]; _wr(o, STR, name); _wr(o, COMP, root)
    open(path, 'wb').write(gzip.compress(b''.join(o)))
