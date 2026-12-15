# Claude's independent encoder, written for the Unary 04 return from the draft 0.4 PDF (pages 2, 8, 9) only. Unchanged.
from itertools import combinations
def pad(items,b):
    m=len(items)//3
    if m%2==0: return list(items),b
    h=1-(b%3)
    return [30*x for x in items]+[10*b+h,10*b+h,10*b-2*h],30*b
def aux(items,b):
    m=len(items)//3; r=4*m
    z=list(items)+[0]*m
    F=lambda i: 10*r**3+4*r*r*i+i*i
    J=100*(b+1); M=100*J*F(r); B=16*M+8*b
    A=[]
    for i in range(1,r+1):
        zi=z[i-1]
        A+=[4*M+8*zi, 6*M+4*(b-zi)+2*J*F(i), 6*M+4*(b-zi)-2*J*F(i),
            5*M+2*(b+zi)-J*F(i), 5*M+2*(b+zi)+J*F(i)]
    return A,B
def walls(B,core):
    n=len(core)+1; D=30*n; H=10*n+2; X=D*B+H
    return [X]*n+[X+D*zc+3 for zc in core]+[H+3-3*n+1]+[2,2], (n,D,H,X)
def target(items,b):
    it,bb=pad(items,b); m=len(it)//3
    A,B=aux(it,bb); s=13*m//2
    core=A+[-B]*(s-1)
    L,par=walls(B,core)
    return L+L,(it,bb,A,B,par)
def accepts(w):
    r=0
    for i,x in enumerate(w):
        r=x-r
        if i<len(w)-1 and r<=0: return False
    return r==0
def three_partition(items,b):
    items=sorted(items)
    if not items: return []
    x=items[0]; rest=items[1:]
    for i,j in combinations(range(len(rest)),2):
        if x+rest[i]+rest[j]==b:
            rr=[v for k,v in enumerate(rest) if k not in (i,j)]
            sub=three_partition(rr,b)
            if sub is not None: return [(x,rest[i],rest[j])]+sub
    return None
