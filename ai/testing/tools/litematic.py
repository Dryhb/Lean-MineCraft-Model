"""Read .litematic -> [(x,y,z,name,props)] schematic-relative, air skipped. Also write_litematic for tests."""
import sys, os
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import nbt

def read(path):
    root = nbt.load(path); out = []
    for reg in root['Regions'].values():
        sx, sy, sz = (reg['Size'][k] for k in 'xyz'); px, py, pz = (reg['Position'][k] for k in 'xyz')
        ax, ay, az = abs(sx), abs(sy), abs(sz)
        # negative size: region spans [pos+size+1 .. pos]; min corner = pos + size + 1
        ox = px + (sx + 1 if sx < 0 else 0); oy = py + (sy + 1 if sy < 0 else 0); oz = pz + (sz + 1 if sz < 0 else 0)
        pal = reg['BlockStatePalette']; bits = max(2, (len(pal) - 1).bit_length())
        longs = reg['BlockStates']; mask = (1 << bits) - 1
        big = 0
        for i, l in enumerate(longs): big |= (l & 0xFFFFFFFFFFFFFFFF) << (64 * i)
        for i in range(ax * ay * az):
            e = pal[(big >> (i * bits)) & mask]; n = e['Name']
            if n.startswith('minecraft:'): n = n[10:]
            if n in ('air', 'cave_air', 'void_air'): continue
            x, z, y = i % ax, (i // ax) % az, i // (ax * az)   # index = x + z*sx + y*sx*sz
            out.append((ox + x, oy + y, oz + z, n, dict(e.get('Properties', {}))))
    return out

def write(path, blocks):
    """blocks: [(x,y,z,name,props)] (x,y,z >= 0); single region, tight bit packing."""
    sx, sy, sz = (max(b[i] for b in blocks) + 1 for i in range(3))
    key = lambda n, p: (n, tuple(sorted(p.items())))
    pal = [('air', ())]; idx = {pal[0]: 0}; arr = [0] * (sx * sy * sz)
    for x, y, z, n, p in blocks:
        k = key(n, p)
        if k not in idx: idx[k] = len(pal); pal.append(k)
        arr[x + z * sx + y * sx * sz] = idx[k]
    bits = max(2, (len(pal) - 1).bit_length()); big = 0
    for i, v in enumerate(arr): big |= v << (i * bits)
    nl = (len(arr) * bits + 63) // 64
    longs = [((big >> (64 * i)) & 0xFFFFFFFFFFFFFFFF) for i in range(nl)]
    longs = [l - (1 << 64) if l >= 1 << 63 else l for l in longs]
    P = []
    for n, p in pal:
        e = {'Name': (nbt.STR, 'minecraft:' + n)}
        if p: e['Properties'] = (nbt.COMP, {k: (nbt.STR, v) for k, v in p})
        P.append(e)
    vec = lambda: (nbt.COMP, {k: (nbt.INT, v) for k, v in zip('xyz', (0, 0, 0))})
    reg = {'Position': vec(), 'Size': (nbt.COMP, {'x': (nbt.INT, sx), 'y': (nbt.INT, sy), 'z': (nbt.INT, sz)}),
           'BlockStatePalette': (nbt.LIST, (nbt.COMP, P)), 'BlockStates': (nbt.LARR, longs)}
    nbt.dump(path, {'Version': (nbt.INT, 6), 'Regions': (nbt.COMP, {'main': (nbt.COMP, reg)})})
