"""Finite controls for the even-multiplicity restriction.
These checks enumerate all exact bins for the small tests. They do not
enumerate permutations of the resulting long alternating-order instances.
"""
from collections import Counter
from itertools import combinations_with_replacement as multisets,combinations
from functools import lru_cache
from stress import source,check,verifyu
from separate import xs as sep_items, B as sep_target

def pad(xs,b):
    if (len(xs)//3)%2==0:return tuple(xs),b
    # Only the three added values are 1 modulo 3.
    return tuple(30*x for x in xs)+(10*b+1-b%3,)*2+(10*b-2+2*(b%3),),30*b

def make(raw,b0):
    xs,b=pad(raw,b0)
    m=len(xs)//3
    check(m>0 and m%2==0 and len(xs)==3*m and sum(xs)==m*b)
    check(all(b<4*x and 2*x<b for x in xs))
    z=xs+(0,)*m
    r=4*m
    F=lambda i:10*r**3+4*r*r*i+i*i
    T=100*(b+1)
    M=100*T*F(r)
    B=16*M+8*b
    U=tuple(4*M+8*x for x in z)
    C=tuple(6*M+4*(b-x)+2*T*F(i) for i,x in enumerate(z,1))
    E=tuple(6*M+4*(b-x)-2*T*F(i) for i,x in enumerate(z,1))
    V=tuple((B-c)//2 for c in C)
    W=tuple((B-e)//2 for e in E)
    A=U+C+E+V+W
    s=13*m//2
    check(len(A)==20*m and sum(A)==s*B and min(A)*5>B and max(A)*2<B)
    check(len(set(A))==len(set(U))+4*r)
    bins=[]
    for i in range(r):
        bins.extend(((C[i],V[i],V[i]), (E[i],W[i],W[i]), (C[i],E[i],U[i])))
    check(all(sum(t)==B for t in bins))
    check(Counter(sum(bins,()))+Counter(U)==Counter(A*2))
    n=len(A)+s
    D=30*n
    H=10*n+2
    X=D*B+H
    Y=tuple(X+D*x+3 for x in A)+(H+3,)*(s-1)+(H+4-3*n,)
    L=(X,)*n+Y+(2,2)
    check(len(L)==53*m+2 and sum(L)==2*n*X+5 and L.count(2)==2)
    check(min(Y)>4 and max(Y)<2*X)
    return xs,b,m,B,M,U,A,bins,n,D,H,X,Y,L

def allbins(A,B):
    # All unordered triples and quadruples using available multiplicities.
    c=Counter(A*2)
    v=sorted(c)
    # Build a table of feasible pairs and use a complementary-sum join.
    pairs={}
    for a,b in multisets(v,2):
        if a==b and c[a]<2:continue
        pairs.setdefault(a+b,[]).append((a,b))
    found=set()
    for a in v:
        for b,d in pairs.get(B-a,[]):
            if a<=b and Counter((a,b,d))<=c:found.add((a,b,d))
    for x in pairs:
        if x*2>B:continue
        for a,b in pairs[x]:
            for d,e in pairs.get(B-x,[]):
                if b<=d and Counter((a,b,d,e))<=c:found.add((a,b,d,e))
    return found

def can_pack(A,bins):
    @lru_cache(None)
    def go(left):
        if not left:return True
        avail=Counter(dict(left))
        eligible=[(v,t) for v,t in pre if t<=avail]
        x=min(avail,key=lambda x:sum(x in v for v,_ in eligible))
        for v,t in eligible:
            if x in v and go(tuple(sorted((avail-t).items()))):return True
        return False
    pre=[(v,Counter(v)) for v in sorted(bins)]
    res=go(tuple(sorted(Counter(A*2).items())))
    go.cache_clear()
    return res

def case(raw,b0,verbose=False):
    xs,b,m,B,M,U,A,bins,n,D,H,X,Y,L=make(raw,b0)
    sol=source(xs,b)
    ok=sol is not None
    check(ok==(source(raw,b0) is not None))
    poss=allbins(A,B)
    expect={tuple(sorted(t)) for t in bins}
    for v in multisets(sorted(set(xs)),3):
        if sum(v)==b and Counter(v)<=Counter(xs*2):
            expect.add(tuple([4*M]+[4*M+8*x for x in v]))
    check(expect==poss)
    check(can_pack(A,poss)==ok)
    if ok:
        groups=bins+[(4*M,)+tuple(4*M+8*x for x in t) for t in sol]
        def half(ts):
            return sum((tuple(X+D*v+3 for v in t)+(H+3 if j+1<len(ts) else H+4-3*n,)
                        for j,t in enumerate(ts)),())
        Q=half(groups[::2])
        R=half(groups[1::2])
        check(len(Q)==len(R)==n and Counter(Q+R)==Counter(Y*2))
        p=(X,)*n
        a=p+(2,2)+R[::-1]
        c=Q+(2,2)+p
        w=tuple(x for pair in zip(a,c) for x in pair)
        verifyu(L*2,w)
    if verbose:print("Source",raw,b0,"YES" if ok else "NO","m after padding",m,"possible bins",len(poss),"final length",len(L)*2)
    return ok

if __name__=="__main__":
    case(sep_items,sep_target,True)
    case((4,4,4,4,4,6,6,6,7),15,True)
    case((4,5,6)*2,15,True)
    case((4,5,6)*3,15,True)
    yes=no=0
    for m,cap in ((1,30),(2,27),(3,15)):
        for b in range(3,cap+1):
            for a in multisets(range(b//4+1,(b+1)//2),3*m):
                if sum(a)!=m*b:continue
                if case(a,b):yes+=1
                else:no+=1
    check((yes,no)==(230,54))
    print("All possible bin types and exact packing of doubled items agree for 284 sources. 230 YES witnesses checked in the final recurrence and 54 NO at packing stage.")
    print("No exhaustive final-order search on these long lists. See AuxReduction.lean for the general result.")
    print("PASS.")
