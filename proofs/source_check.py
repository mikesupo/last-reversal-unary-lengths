# My own total maps on optional records, written from pages 2, 4, 5, 8-11 of the draft, compared
# with what Lean prints for Unary.Source.wall, free and doubled in RecordExamples.lean.
import sys,os,re,json
sys.path.insert(0,os.path.dirname(os.path.abspath(__file__)))
from enc import target
from collections import Counter
def valid(r):
    if r is None: return False
    items,b,m=r
    return b>0 and m>0 and len(items)==3*m and sum(items)==m*b and all(b<4*x and 2*x<b for x in items)
def direct(items,b,eps):
    m=len(items)//3; n=4*m; D=30*n; H=10*n+2; X=D*b+H
    return [X]*n+[X+D*x+3 for x in items]+[H+3]*(m-1)+[H+3-3*n+eps]
def wall(r):    return direct(r[0],r[1],1)+[2,2] if valid(r) else [2,2]
def free(r):    return direct(r[0],r[1],0) if valid(r) else [5,5,5,5]
def doubled(r): return target(list(r[0]),r[1])[0] if valid(r) else [2,2,2,2]
cases=[None,([4,5,6],15,1),([4,5,6,4,5,6],15,2),([4,4,4,4,4,6,6,6,7],15,3),([5,5,6],16,1),
       ([4,5,6],0,1),([4,5,6],-15,1),([],15,0),([4,5,6],15,2),([4,5,6,4,5,6],15,1),([4,5,7],15,1),
       ([3,6,6],15,1),([4,6,6],16,1),([10,6,6,6,6,6],20,2),([-1,8,8],15,1),([0,7,8],15,1)]
why=["no record","valid","valid","valid","valid","b = 0","b < 0","m = 0","wrong length","wrong length",
     "wrong total","item below b/4","item equal to b/4","item equal to b/2","negative item","zero item"]
out=open(sys.argv[1],encoding='utf8').read()
start=out.index('[[2, 2],')
dec=json.JSONDecoder(); lists=[]; pos=start
for _ in range(3):
    while out[pos]!='[': pos+=1
    v,end=dec.raw_decode(out,pos); lists.append(v); pos=end
W,F,Dd=lists; ok=len(W)==len(F)==len(Dd)==len(cases); entries=0
for i,r in enumerate(cases):
    a=wall(r)==W[i]; b=free(r)==F[i]; c=Counter(doubled(r))==Counter(Dd[i]) and len(Dd[i])==len(doubled(r))
    two=Dd[i].count(2)==4 and all(v%2==0 for v in Counter(Dd[i]).values()) and all(x==2 or x>4 for x in Dd[i])
    ok=ok and a and b and c and two; entries+=len(W[i])+len(F[i])+len(Dd[i])
    print("case %2d %-18s| wall %3d entries, same list: %s | free %3d, same list: %s | doubled %3d, same multiset: %s, shape: %s"%(i,why[i],len(W[i]),a,len(F[i]),b,len(Dd[i]),c,two))
print("all",len(cases),"cases agree:",ok,"|",entries,"entries compared")
sys.exit(0 if ok else 1)
