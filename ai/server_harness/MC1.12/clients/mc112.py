#!/usr/bin/env python3
"""Python client for the MC1.12 server harness (JSON-lines protocol, see ../README.md).

    from mc112 import Harness
    with Harness() as h:
        h.reset()
        h.set(0, 100, 0, 'sticky_piston', facing='up')
        h.set(0, 101, 0, 'slime')
        h.place(1, 100, 0, 'redstone_block')          # the trigger (setBlockState flags 3: updates neighbours)
        for st in h.tick(4, region=[-2, 99, -2, 2, 104, 2]):
            print(st['time'], [(b['pos'], b['state']) for b in st['blocks']])
"""
import json, os, subprocess

HERE = os.path.dirname(os.path.abspath(__file__))


class Harness:
    def __init__(self, exe=os.path.join(HERE, '..', 'harness.sh')):
        self.p = subprocess.Popen([exe], stdin=subprocess.PIPE, stdout=subprocess.PIPE, text=True, bufsize=1)
        hello = json.loads(self.p.stdout.readline())
        assert hello.get('ok'), hello

    def call(self, **req):
        self.p.stdin.write(json.dumps(req) + '\n'); self.p.stdin.flush()
        r = json.loads(self.p.stdout.readline())
        if not r.get('ok'): raise RuntimeError(r.get('error'))
        return r

    def reset(self, **kw): return self.call(cmd='reset', **kw)
    def set(self, x, y, z, block, note=None, powered=None, **props):
        r = dict(cmd='set', x=x, y=y, z=z, block=block, props={k: str(v).lower() for k, v in props.items()})
        if note is not None: r['note'] = note
        if powered is not None: r['powered'] = powered
        return self.call(**r)
    def place(self, x, y, z, block, flags=3, **props):
        return self.call(cmd='place', x=x, y=y, z=z, block=block, flags=flags, props={k: str(v).lower() for k, v in props.items()})
    def entity(self, type, pos, motion=(0, 0, 0), **props): return self.call(cmd='entity', type=type, pos=list(pos), motion=list(motion), props=props)
    def schedule(self, x, y, z, block='observer', delay=2): return self.call(cmd='schedule', x=x, y=y, z=z, block=block, delay=delay)
    def update(self, x, y, z, from_block='air'): return self.call(cmd='update', x=x, y=y, z=z, from_block=from_block)
    def tick(self, n=1, region=None, dump=True):
        r = dict(cmd='tick', n=n, dump=dump)
        if region: r['region'] = region
        return self.call(**r)['states']
    def state(self, region=None, text=False):
        r = dict(cmd='state', text=text)
        if region: r['region'] = region
        return self.call(**r)['state']
    def close(self):
        if self.p.poll() is None:
            try: self.call(cmd='quit')
            except Exception: pass
        self.p.wait()
    def __enter__(self): return self
    def __exit__(self, *a): self.close()


if __name__ == '__main__':
    with Harness() as h:
        h.reset()
        h.set(0, 100, 0, 'sticky_piston', facing='up'); h.set(0, 101, 0, 'slime')
        h.place(1, 100, 0, 'redstone_block')
        for st in h.tick(4, region=[-1, 99, -1, 1, 104, 1]):
            print(st['time'], [(b['pos'], b['state']) for b in st['blocks']])
