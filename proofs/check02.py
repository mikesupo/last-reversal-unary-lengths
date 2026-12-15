"""S.A.I.L. | Unary 02 | independent follow-up. Python 3.10+ standard library.
Run python check02.py to test. Add --csv to write the detailed 852-entry witness.
Checks finite instances. No enumeration of all 216-, 428- or 852-entry orders.
"""
from collections import Counter
from functools import lru_cache
from itertools import combinations, combinations_with_replacement as multi
import csv,sys

def require(b):
    if not b: raise AssertionError("failed check")

def source(xs,b):
    if not xs:return ()
    for j,k in combinations(range(1,len(xs)),2):
        triple=xs[0],xs[j],xs[k]
        if sum(triple)!=b:continue
        rest=tuple(v for i,v in enumerate(xs) if i not in (0,j,k))
        tail=source(rest,b)
        if tail is not None:return (triple,)+tail
    return None

def auxiliary(raw,b):
    xs=tuple(raw)
    require(len(xs)%3==0 and len(xs)>0 and sum(xs)==b*(len(xs)//3))
    require(all(b<4*x and 2*x<b for x in xs))
    if (len(xs)//3)%2:
        h=1-b%3
        xs=tuple(30*x for x in xs)+(10*b+h,10*b+h,10*b-2*h)
        b*=30
    m=len(xs)//3
    require(sum(xs)==m*b and all(b<4*x and 2*x<b for x in xs))
    r=4*m
    F=lambda i:10*r**3+4*r*r*i+i*i
    J=100*(b+1)
    M=100*J*F(r)
    B=16*M+8*b
    A=[]; forced=[]; U=[]
    for i,z in enumerate(xs+(0,)*m,1):
        u=4*M+8*z
        U.append(u)
        A.append(u)
        cc=[]
        for sign in (1,-1):
            c=6*M+4*(b-z)+sign*2*J*F(i)
            v=5*M+2*(b+z)-sign*J*F(i)
            A.extend((c,v)); cc.append(c); forced.append((v,v,c))
        forced.append((u,*cc))
    require(sum(A)*2==13*m*B and len(A)==20*m)
    require(2*max(A)<B<5*min(A))
    require(all(sum(t)==B for t in forced))
    require(Counter(sum(forced,()))+Counter(U)==Counter(A*2))
    return m,b,M,B,tuple(A),tuple(U),forced

def pack(A,groups):
    # Exact cover by counts. Branch over all groups containing a remaining value.
    # The input is the numeric multiset and groups found without type filters.
    vv=tuple(sorted(set(A)))
    pos={v:i for i,v in enumerate(vv)}
    by_value={v:[] for v in vv}
    for t in groups:
        coeff=tuple((pos[v],n) for v,n in Counter(t).items())
        for v in set(t):by_value[v].append(coeff)
    order=sorted(vv,key=lambda v:len(by_value[v]))
    @lru_cache(None)
    def go(remaining):
        if not any(remaining):return True
        x=next(v for v in order if remaining[pos[v]])
        for t in by_value[x]:
            if any(remaining[j]<k for j,k in t):continue
            s=list(remaining)
            for j,k in t:s[j]-=k
            if go(tuple(s)):return True
        return False
    supply=Counter(A*2)
    return go(tuple(supply[v] for v in vv))

def inspect(tag,xs,b,expected):
    triples=source(xs,b)
    require((triples is not None)==expected)
    m,p,M,B,A,U,forced=auxiliary(xs,b)
    supply=Counter(A*2)
    pool=sorted(supply)
    groups={t for count in (3,4) for t in multi(pool,count)
            if sum(t)==B and Counter(t)<=supply}
    # Classification is applied only AFTER enumerating all numeric groups.
    shape=lambda t:tuple((x+M//2)//M for x in t)
    kinds=Counter(shape(t) for t in groups)
    require(set(kinds)<={(5,5,6),(4,6,6),(4,4,4,4)})
    require(kinds[5,5,6]==8*m and kinds[4,6,6]==4*m)
    require({t for t in groups if len(t)==3}=={tuple(sorted(t)) for t in forced})
    for t in groups:
        if len(t)==4:
            require(all(x in U for x in t))
            z=tuple((x-4*M)//8 for x in t)
            require(sum(z)==p and z.count(0)==1)
    hit=pack(A,groups)
    require(hit==expected)
    print(tag,'| source',triples if triples else 'NO','| 556,466,4444',
          (kinds[5,5,6],kinds[4,6,6],kinds[4,4,4,4]),'| packing',hit)

def asymmetric():
    raw=(4,5,6)*8
    m,b,M,B,A,U,forced=auxiliary(raw,15)
    require(m==8 and len(forced)==96)
    fours=[U[i:i+3]+(U[24+i//3],) for i in range(0,24,3)]
    require(all(sum(t)==B for t in fours))
    rows=[forced[:53],forced[53:]+fours]
    n=212
    D=30*n; H=10*n+2; X=D*B+H
    reset=H+3; special=H+4-3*n
    encode=lambda t:X+D*t+3
    P=(X,)*n
    L=P+tuple(map(encode,A))+(reset,)*51+(special,2,2)
    def sequence(row):
        out=[]
        for t in row:out.extend(tuple(map(encode,t))+(reset,))
        out[-1]=special
        require(len(out)==n and sum(out)==n*X+1)
        return tuple(out)
    Q,R=map(sequence,rows)
    # Leading 2 on the odd side AND trailing 2 on the even side.
    a=(2,)+P+(2,)+R
    c=Q[::-1]+(2,)+P+(2,)
    w=tuple(x for pair in zip(a,c) for x in pair)
    require(len(w)==852 and w[0]==w[-1]==2 and w.count(2)==4)
    require(Counter(w)==Counter(L+L) and Counter(a)!=Counter(c))
    require(Counter(a)!=Counter(L) and Counter(c)!=Counter(L))
    require(a.count(reset)==50 and c.count(reset)==52)
    require(a.count(special)==c.count(special)==1)
    require(sum(a)==sum(c)==sum(L))
    residual=[0]
    for x in w:residual.append(x-residual[-1])
    require(min(residual[1:-1])==1 and residual[-1]==0)
    # Decode directly from the two orientations of the woven order.
    recovered=[]
    for v in (w,w[::-1]):
        odd=v[::2]; even=v[1::2]
        require(odd[0]==2 and odd[1:n+1]==P and odd[n+1]==2)
        q=even[:n][::-1]
        require(q[-1]==special)
        bins=[]; group=[]; delta=0
        for i,x in enumerate(q,1):
            delta+=x-X
            if i<n:require(0<=delta<X)
            if x in (reset,special):
                require(sum(group)==B)
                bins.append(tuple(group));group=[]
            else:
                y=(x-X-3)//D
                require(encode(y)==x and 0<y<=B)
                group.append(y)
        require(not group and delta==1)
        recovered.append(bins)
    require(recovered==rows)
    require(Counter(sum(recovered[0]+recovered[1],()))==Counter(A+A))
    print('m=8 | decoded group counts',[(len(g),Counter(map(len,g))) for g in recovered])
    print('Length',len(w),'| first and last',w[0],w[-1],'| ordinary resets by parity',
          a.count(reset),c.count(reset),'| minimum proper residual',min(residual[1:-1]),'| final',residual[-1])
    if '--csv' in sys.argv:
        with open('Witness852.csv','w',encoding='utf8',newline='') as f:
            writer=csv.writer(f)
            writer.writerow(['index','parity','entry','residual'])
            for i,x in enumerate(w,1):
                writer.writerow([i,'odd' if i%2 else 'even',x,residual[i]])

if __name__=='__main__':
    inspect('Neon even YES',(4,4,7,5,5,5),15,True)
    inspect('Neon corrected YES',(4,4,4,5,6,7),15,True)
    inspect('Replacement even NO',(4,4,4,6,6,6),15,False)
    inspect('Odd NO with a triple',(4,4,4,4,4,6,6,6,7),15,False)
    inspect('Page 7 source, auxiliary encoding',(13,14,15,16,17,17,19,19,23),51,False)
    asymmetric()
    print('PASS')

