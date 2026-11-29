# reproduces UM.Pos.hash / spread / bucket (cap 16: 3 puts) for the two observed vacated cells
def w32(i): return i & 0xFFFFFFFF
def h(x,y,z): return w32((y+z*31)*31+x)
def bucket(p,cap=16):
    k=h(*p); return (k^(k>>16))%cap
def order(o):  # rel cells (2,0,2) [north observer-side z+] and (2,0,0)
    a=(o[0]+2,o[1],o[2]+2); b=(o[0]+2,o[1],o[2]+0)
    return bucket(a),bucket(b)
if __name__=='__main__':
    for x in range(0,20):
        print((x,64,0),order((x,64,0)))
