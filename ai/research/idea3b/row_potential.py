import sys
D=int(sys.argv[1]); NP=int(sys.argv[2])
sys.argv=['g',str(D),str(NP),'(0,)','3']
src=open(__import__('os').path.join(__import__('os').path.dirname(__file__),'row_game.py')).read().split("V=[0]*len(states)")[0]
exec(src)
def psi(xt,p):
    u,inv,ext,imm=p
    if u>=1: return 3
    if u<=-2: return 0
    if u==0: return 3 if ext else 3-max(0,inv-xt)
    return 0 if ext else max(0,xt-max(inv,imm))
def Psi(s): return sum(psi(s[0],p) for p in s[1:])
bad=0
for i,s in enumerate(states):
    for j,w in E[i]:
        if w+Psi(states[j])>Psi(s): bad+=1
print("violations",bad)
