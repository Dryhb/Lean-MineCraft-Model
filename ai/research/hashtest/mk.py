import sys, os, json
sys.path.insert(0, '../../testing/tools'); import litematic
def mkb(l, dz=0): return [(x,y,z+dz,n,p) for x,y,z,n,p in l]
P=lambda **k:{a:str(b).lower() for a,b in k.items()}
start=[(1,0,1,'piston',P(facing='east',extended=False)),(2,0,1,'slime_block',{}),(2,0,0,'sandstone',{}),(2,0,2,'sandstone',{}),
 (1,0,2,'observer',P(facing='east',powered=False)),(1,0,0,'observer',P(facing='east',powered=False)),
 (0,0,2,'piston',P(facing='north',extended=False)),(0,0,0,'piston',P(facing='south',extended=False)),(0,0,1,'sandstone',{})]
litematic.write('start.litematic', start)
common=[(1,0,1,'piston',P(facing='east',extended=True)),(1,1,1,'redstone_block',{}),(2,0,1,'piston_head',{'facing':'east','short':'false','type':'normal'}),
 (3,0,0,'sandstone',{}),(3,0,1,'slime_block',{}),(3,0,2,'sandstone',{}),
 (1,0,2,'observer',P(facing='east',powered=False)),(1,0,0,'observer',P(facing='east',powered=False))]
pst=lambda f,z:(0,0,z,'piston',P(facing=f,extended=False))
e1=common+[pst('south',0),(0,0,2,'sandstone',{}),pst('north',3)]   # origin (0,64,0)
e2=common+[pst('south',-1),(0,0,0,'sandstone',{}),pst('north',2)]  # origin (12,64,0)
litematic.write('end_o1.litematic', mkb(e1,0)); litematic.write('end_o2.litematic', mkb(e2,1))
