"""S.A.I.L. | exact C1 cross-checks, Python 3.10+, standard library.
Default includes size 4. Use --quick to omit the wider 2,575-input sweep.
The order search sees only lengths. It has no access to the encoded data.
"""
from itertools import combinations_with_replacement as lists, product, accumulate
from collections import Counter
from math import prod
import sys

def check(ok):
    if not ok:
        raise AssertionError('audit failed')

def make(xs,t,base=4):
    n=len(xs)
    C=1+sum(xs)+t
    tags=[C*base**i for i in range(n)]
    U=sum(tags)+t
    H=1+U+2*sum(tags)+sum(xs)
    W=10*H
    if base==4:
        check(H==C*4**n)
    pairs=[(W+10*g,W+10*(g+x)) for g,x in zip(tags,xs)]
    Y=W+10*U-1
    L=(2,2,Y)+(W,)*(n-1)+sum(pairs,())
    check(len(L)==3*n+2 and min(L[2:])>4 and max(L)<2*W)
    return L,(C,U,H,W,Y,pairs)

def find(L):
    # Mixed-radix indices describe a multiset of unused walls. Repeated
    # lengths share a single count. States with no completion are cached.
    cnt=sorted(Counter(L).items())
    size=prod(m+1 for w,m in cnt)
    sums=[0]
    edges=[[]]
    for w,m in cnt:
        stride=len(sums)
        sums=[s+j*w for j in range(m+1) for s in sums]
        edges=[[(v,n+j*stride) for v,n in e]+([(w,k+(j-1)*stride)] if j else [])
               for j in range(m+1) for k,e in enumerate(edges)]
    seen=bytearray(size*size)
    path=[]
    def grow(i,j,depth):
        key=i*size+j
        if seen[key]:
            return False
        if depth==2:
            path.extend([sums[j],sums[i]])
            return True
        # Once the active side adds a wall, its remaining total must
        # drop strictly below the remaining total of the other side.
        stop=sums[j]
        for w,nxt in edges[i]:
            if sums[nxt]<stop and grow(j,nxt,depth-1):
                path.append(w)
                return True
        seen[key]=1
        return False
    answer=grow(size-1,size-1,2*len(L))
    if not answer:
        return None
    path.reverse()
    A,B=path[::2],path[1::2]
    check(sorted(A)==sorted(B)==sorted(L))
    v=list(accumulate(A))
    check(all(v[i]<p<v[i+1] for i,p in enumerate(list(accumulate(B))[:-1])))
    return A,B

def decode(xs,t,pars,AB):
    C,U,H,W,Y,pairs=pars
    A,B=AB
    for j,w in enumerate(A):
        if w!=2 or j==0:
            continue
        check(j<len(A)-1 and sum(B[:j])-sum(A[:j])==1)
        a,b=Counter(A[:j]),Counter(B[:j])
        def co(w):
            return b[w]-a[w]
        e,d=co(Y),co(2)
        q=co(W)+e+sum(co(x)+co(y) for x,y in pairs)
        check(q+d==0)
        residual=e*U+sum(co(w)*((w-W)//10) for row in pairs for w in row)
        check(abs(residual)<H and 10*(H*q+residual)+2*d-e==1)
        check((q,residual,e,d)==(0,0,-1,0))
        check(all((co(x),co(y)) in [(0,1),(1,0)] for x,y in pairs))
        bits=tuple(co(y) for x,y in pairs)
        check(sum(x*b for x,b in zip(xs,bits))==t)
        return bits
    raise AssertionError('no noninitial short wall')

def ordinary(xs,t):
    return any(sum(x*b for x,b in zip(xs,bs))==t for bs in product([0,1],repeat=len(xs)))

def cancellation():
    for base in [2,3,4]:
        wrong=missed=found=no=0
        first=None
        for n,cap in [(1,12),(2,7),(3,3)]:
            for xs in lists(range(1,cap+1),n):
                for t in range(1,sum(xs)+2):
                    L,pars=make(xs,t,base)
                    AB=find(L)
                    yes=ordinary(xs,t)
                    if AB and not yes:
                        wrong+=1
                        if first is None:
                            first=xs,t,AB
                    if yes and not AB:
                        missed+=1
                    if yes:
                        found+=1
                    else:
                        no+=1
                    if AB and base==4:
                        decode(xs,t,pars,AB)
        check((found,no)==(133,279))
        print(f'Base {base} | 412 inputs, {no} NO | false YES {wrong}, false NO {missed}')
        if first:
            print('first false YES (x,t,(A,B))',first)
        if base==4:
            check(wrong==missed==0)

def wide():
    totals=[0]*4
    for n,cap in [(1,30),(2,12),(3,6),(4,3)]:
        yes=no=signed=decoded=0
        for xs in lists(range(1,cap+1),n):
            for t in range(1,sum(xs)+(4 if n==1 else 3)):
                L,pars=make(xs,t)
                AB=find(L)
                check(bool(AB)==ordinary(xs,t))
                if AB:
                    yes+=1
                    decode(xs,t,pars,AB)
                    decoded+=1
                else:
                    no+=1
                    signed+=int(any(sum(x*b for x,b in zip(xs,bs))==t
                                    for bs in product([-1,0,1],repeat=n)))
        print(f'n={n}: YES {yes}, NO {no}, signed-only {signed}, decoded {decoded}',flush=True)
        totals=[a+b for a,b in zip(totals,(yes,no,signed,decoded))]
    print('Totals YES, NO, signed-only, decoded:',totals)
    check(totals==[648,1927,154,648])

if __name__=='__main__':
    cancellation()
    if '--quick' not in sys.argv:
        wide()
    print('PASS. These are finite consistency checks.')

