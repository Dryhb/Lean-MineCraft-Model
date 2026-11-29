#!/usr/bin/env python3
"""Write synthetic case 'synthetic_push': piston(east) + sandstone, redstone block trigger. Expected end: piston extended, head, sandstone pushed."""
import sys, os, json
HERE = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, HERE)
import litematic
d = os.path.join(HERE, '..', 'cases', 'synthetic_push'); os.makedirs(d, exist_ok=True)
P = lambda f, e='false': {'facing': f, 'extended': e}
# start: piston at x0, sandstone at x1; room at z1 for trigger (schematic size z=2 not needed)
litematic.write(os.path.join(d, 'start.litematic'), [(0, 0, 0, 'piston', P('east')), (1, 0, 0, 'sandstone', {})])
litematic.write(os.path.join(d, 'end.litematic'), [(0, 0, 0, 'piston', P('east', 'true')),
    (1, 0, 0, 'piston_head', {'facing': 'east', 'type': 'normal', 'short': 'false'}), (2, 0, 0, 'sandstone', {}),
    (0, 0, 1, 'redstone_block', {})])
json.dump({'name': 'synthetic_push', 'triggers': [{'x': 0, 'y': 0, 'z': 1, 'block': 'redstone_block'}],
           'max_ticks': 10, 'notes': 'synthetic: piston pushes one sandstone'}, open(os.path.join(d, 'scenario.json'), 'w'), indent=1)
