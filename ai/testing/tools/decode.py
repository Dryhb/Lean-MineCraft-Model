"""MC block name/props -> Lean line `x y z name k=v ...`. Raises Unsupported."""
class Unsupported(Exception): pass

PLAIN = {'sandstone', 'glass', 'redstone_block', 'slime_block', 'honey_block'}
b01 = lambda p, k: '1' if p.get(k, 'false') == 'true' else '0'

def block(name, p):
    """-> (lean_name, 'k=v k=v') ; name without minecraft: prefix"""
    if name in PLAIN: return name, ''
    if name == 'cyan_glazed_terracotta': return name, 'facing=' + p.get('facing', 'north')
    if name == 'observer': return name, 'facing=%s powered=%s' % (p.get('facing', 'south'), b01(p, 'powered'))
    if name == 'note_block': return name, 'instrument=%s note=%s powered=%s' % (p.get('instrument', 'harp'), p.get('note', '0'), b01(p, 'powered'))
    if name == 'redstone_lamp': return name, 'lit=' + b01(p, 'lit')
    if name in ('piston', 'sticky_piston'):
        return 'piston', 'sticky=%d facing=%s extended=%s' % (name == 'sticky_piston', p.get('facing', 'north'), b01(p, 'extended'))
    if name == 'piston_head':
        return name, 'sticky=%d facing=%s short=%s' % (p.get('type', 'normal') == 'sticky', p.get('facing', 'north'), b01(p, 'short'))
    if name == 'iron_trapdoor':
        return name, 'facing=%s half=%s open=%s powered=%s' % (p.get('facing', 'north'), p.get('half', 'bottom'), b01(p, 'open'), b01(p, 'powered'))
    raise Unsupported('unsupported block ' + name)

def line(x, y, z, name, p):
    n, ps = block(name, p); return ('%d %d %d %s %s' % (x, y, z, n, ps)).rstrip()

KINDS = ('fire', 'update', 'pulse')   # fire = observer at x y z fires; update = neighbour update delivered to the block at x y z; pulse = redstone block at x y z for 1 gt

def parse_trigger(t):
    """t: dict(x,y,z,block) / dict(x,y,z,kind) or [x,y,z,'block[props]'/'name k=v'/kind] -> trigger.txt line.
    block like 'redstone_block' or 'observer facing=east' -> 'poke ...'; kind 'fire'/'update' -> 'fire x y z' / 'update x y z'."""
    if isinstance(t, dict): x, y, z, b = t['x'], t['y'], t['z'], t.get('kind') or t['block']
    else: x, y, z, b = t
    if b in KINDS: return '%s %d %d %d' % (b, x, y, z)
    w = b.replace('minecraft:', '').replace('[', ' ').replace(']', '').replace(',', ' ').split()
    p = dict(a.split('=') for a in w[1:])
    if w[0] == 'air': return 'poke %d %d %d air' % (int(x), int(y), int(z))   # triggers only (breaks the block); world decoding still rejects air
    return 'poke ' + line(int(x), int(y), int(z), w[0], p)
