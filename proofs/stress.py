"""S.A.I.L. | Strong hardness checks. Python 3.10+, standard library only.
The original two-order search in audit.py receives only L.
The unrestricted search receives only the combined list.
"""
from collections import Counter
from functools import lru_cache
from itertools import combinations, combinations_with_replacement as multisets, accumulate, permutations, product
from audit import find
import sys

def check(p):
    if not p:
        raise AssertionError("check failed")

def source(xs,B):
    @lru_cache(None)
    def go(s):
        if not s: return ()
        for j,k in combinations(range(1,len(s)),2):
            a,b,c=s[0],s[j],s[k]
            if a+b+c!=B:continue
            ans=go(tuple(x for i,x in enumerate(s) if i not in (0,j,k)))
            if ans is not None:return ((a,b,c),)+ans
    return go(tuple(sorted(xs)))

def build(xs,B):
    m=len(xs)//3
    check(m>0 and len(xs)==3*m and sum(xs)==m*B and all(B<4*x and 2*x<B for x in xs))
    n=4*m
    D=30*n
    H=10*n+2
    X=D*B+H
    Y=tuple(X+D*x+3 for x in xs)+(H+3,)*(m-1)+(H+4-3*n,)
    U=(X,)*n+Y[:-1]+(Y[-1]-1,)
    L=(X,)*n+Y+(2,2)
    check(sum(U)==2*n*X and sum(L)==2*n*X+5 and min(U)>4 and min(Y)>4)
    return n,D,H,X,Y,U,L

def unrestricted(M):
    # One permutation, no restrictions on parity or on the endpoint entries.
    cnt=sorted(Counter(M).items())
    W=[x for x,_ in cnt]
    @lru_cache(None)
    def go(left,r):
        if sum(left)==1:
            return (r,) if r in W and left[W.index(r)] else None
        for i,x in enumerate(W):
            if left[i] and x>r:
                tail=go(left[:i]+(left[i]-1,)+left[i+1:],x-r)
                if tail is not None: return (x,)+tail
    res=go(tuple(v for _,v in cnt),0)
    go.cache_clear()
    return res

def verifyw(L,A,B):
    check(Counter(A)==Counter(B)==Counter(L))
    a,b=list(accumulate(A)),list(accumulate(B))
    check(all(x<y<z for x,y,z in zip(a,b,a[1:])))
def verifyu(M,w):
    check(Counter(M)==Counter(w))
    r=list(accumulate(w, lambda a,b:b-a, initial=0))
    check(r[-1]==0 and min(r[1:-1])>0)

def forward(xs,B,trips):
    n,D,H,X,Y,U,L=build(xs,B)
    q=()
    for j,t in enumerate(trips):
        q+=tuple(X+D*x+3 for x in t)+((H+3) if j+1<len(trips) else (H+4-3*n),)
    p=(X,)*n
    a=p+(2,2)+q[::-1]
    b=q+(2,2)+p
    verifyw(L,a,b)
    u=tuple(z for v in zip(p,q[:-1]+(q[-1]-1,)) for z in v)
    verifyu(U,u)
    return a,b,u

def unpack(xs,B,y,eps):
    n,D,H,X,Y,_,_=build(xs,B)
    check(Counter(y)==Counter(Y[:-1]+(Y[-1]-(1-eps),)))
    zs=[]
    for v in y:
        if v<X:zs.append(-B)
        else:
            check((v-X-3)%D==0)
            zs.append((v-X-3)//D)
    check(Counter(zs)==Counter(tuple(xs)+(-B,)*(len(xs)//3)))
    levels=list(accumulate(zs))
    check(all(0<=u<=B for u in levels))
    check(all(zs[i+3]==-B and sum(zs[i:i+3])==B for i in range(0,n,4)))
    return zs

def case(xs,B,allorders=True):
    n,D,H,X,Y,U,L=build(xs,B)
    sol=source(xs,B)
    if sol is not None: forward(xs,B,sol)
    if allorders:
        ab=find(L)
        check((ab is not None)==(sol is not None))
        if ab:
            a,b=ab
            verifyw(L,a,b)
            y=b[:n]
            check(tuple(a[:n]) in ((X,)*n,(2,)+(X,)*(n-1)))
            unpack(xs,B, y[::-1] if a[0]==2 else y,1)
    w=unrestricted(U)
    check((w is not None)==(sol is not None))
    if w:
        verifyu(U,w)
        if w[0]!=X:w=w[::-1]
        check(w[::2]==(X,)*n)
        unpack(xs,B,w[1::2],0)
    return sol is not None
def sweep(m,maxB):
    p=q=0
    for B in range(3,maxB+1):
        for xs in multisets(range(B//4+1,(B+1)//2),3*m):
            if sum(xs)!=m*B:continue
            if case(xs,B):p+=1
            else:q+=1
    return p,q

def mirror_control():
    from mirror import mirror
    L=(2,2,32,32,64,64,64,72,80,129)
    A=(64,72,64,64,2,2,32,80,32,129)
    C=(129,32,72,32,2,2,64,64,80,64)
    verifyw(L,A,C)
    check(find(L) is not None and mirror(L) is None)
    gaps=[y-x for x,y in zip(accumulate(A),accumulate(C))]
    print("Ten-wall control, strict prefixes and final zero. Gaps",gaps)
    # All choices of indexed P- and Q-entries, with a third option of neither.
    # In a mirror with two shortest 2s a unit gap must occur no later than
    # the end of the disjoint head pair, even when the middle is empty.
    patterns=set()
    for codes in product((0,1,2),repeat=len(L)):
        if codes.count(1)!=codes.count(2):continue
        p=tuple(x for x,c in zip(L,codes) if c==1)
        q=tuple(x for x,c in zip(L,codes) if c==2)
        if sum(q)-sum(p)==1:patterns.add((p,q))
    checked=0
    for p,q in sorted(patterns):
        for a in set(permutations(p)):
            for c in set(permutations(q)):
                checked+=1
                s,v=list(accumulate(a)),list(accumulate(c))
                check(not all(x<y<z for x,y,z in zip(s,v,s[1:])))
    check(len(patterns)>0)
    print("Mirror control. All",3**len(L),"indexed three-way assignments. Distinct unordered pairs at gap one",len(patterns),"order pairs checked",checked,"valid 0.")
    for L in [(2,2,5,5,5,10),(2,2,5,5,5,10,100)]:
        check(find(L) is None)
        print("Neon control",L,"unordered 14/15, full NO.")

def naive_control():
    xs=(4,4,4,4,4,6,6,6,7)
    m=3
    B=15
    W=1000
    Y=W+10*B-1
    P=(W,W,Y)
    Q=(W+40,W+40,W+70)
    Z=(W+40,)*3+(W+60,)*3+(W,)*4+(Y,)*2+(2,)*4
    L=tuple(W+10*x for x in xs)+(W,)*(2*m)+(Y,)*m+(2,)*(m+1)
    check(source(xs,B) is None)
    verifyw(L,P+Z+Q[::-1],Q+Z+P[::-1])
    n,D,H,X,y,u,l=build(xs,B)
    check(sum(y)-n*X==1)
    check(not case(xs,B))
    print("Valid triple but no partition",xs,"b",B,"naive YES, new wall NO, new unrestricted NO.")
    for m in (4,8,16,32,64):
        t=((4,5,6),)*m
        forward(sum(t,()),15,t)
    print("Constructive YES through m=64, including 514 walls. No exhaustive claim for large instances.")

if __name__=="__main__":
    mirror_control()
    naive_control()
    if "--quick" not in sys.argv:
        for m,cap,expect in [(1,30,(73,0)),(2,27,(132,51)),(3,15,(25,3))]:
            result=sweep(m,cap)
            check(result==expect)
            print("m",m,"b 3 through",cap,"YES and NO",result,"both searches agree.",flush=True)
        print("284 source lists, 230 YES, 54 NO. No disagreements. Finite tests only.")
    print("PASS.")

