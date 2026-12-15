# Page 12 of the draft with exact rational arithmetic: supporting-line bound, realization,
# balance, the 2k-4 fallback, and the sweep at matched supply. Standard library only.
import sys,os,random,itertools
from fractions import Fraction as Fr
def excess(L,fl,z): return sum(l*max(z-f,0) for l,f in zip(L,fl))
def active(L,fl,z): return sum(l for l,f in zip(L,fl) if f<z)          # strictly active length
def blocks(L,al,be):
    """Sign blocks of E_alpha - E_beta on [0,1] with zeros discarded: list of (sign, points)."""
    pts=sorted(set(al)|set(be)|{Fr(0),Fr(1)}); out=[]
    for z in pts:
        d=excess(L,al,z)-excess(L,be,z)
        if d==0: continue
        s=1 if d>0 else -1
        if out and out[-1][0]==s: out[-1][1].append(z)
        else: out.append((s,[z]))
    return out
def prefix_sums(L,order): 
    s=0; out=[]
    for i in order: s+=L[i]; out.append(s)
    return out
def realize(L,a,c,sel):
    """sel: list of (label, count): label 0 = order a, 1 = order c; count = walls of that order
    active after the step. Follows 'Every such sequence can be realized' literally."""
    T=sum(L); orders=(a,c); fl=[[None]*len(L),[None]*len(L)]; cnt=[0,0]
    P=(prefix_sums(L,a),prefix_sums(L,c)); t=Fr(1); prev=0
    for j,(lab,q) in enumerate(sel):
        for i in orders[lab][cnt[lab]:q]: fl[lab][i]=t
        cnt[lab]=q; p=P[lab][q-1]; assert p>prev
        t+=Fr(1,p) if j==0 else Fr(2,p-prev); prev=p
    lead=sel[-1][0]; trail=1-lead
    for i in orders[trail][cnt[trail]:]: fl[trail][i]=t
    t+=Fr(1,T-prev)
    for i in orders[lead][cnt[lead]:]: fl[lead][i]=t
    s=1+t
    return [f/s for f in fl[0]],[f/s for f in fl[1]]
def check_realization(L,a,c,sel,name):
    al,be=realize(L,a,c,sel); k=len(L)
    inside=all(0<f<1 for f in al+be); differ=all(x!=y for x,y in zip(al,be))
    bal=sum(l*f for l,f in zip(L,al))==sum(l*f for l,f in zip(L,be))
    bl=blocks(L,al,be); ok=inside and differ and bal and len(bl)==len(sel)
    alt=all(bl[i][0]!=bl[i+1][0] for i in range(len(bl)-1))
    print("  %-34s k %2d | floors in (0,1) %s | differ on every wall %s | balance %s | leads %d | reversals %d (2k-3 = %d)"%(name,k,inside,differ,bal,len(bl),len(bl)-1,2*k-3),flush=True)
    assert ok and alt
    return len(bl)-1,al,be
def full_selection(k): return [(j%2,j//2+1) for j in range(2*k-2)]     # a1,c1,a2,c2,...
def interlaces(L,a,c):
    A=prefix_sums(L,a); C=prefix_sums(L,c)
    return all(A[j]<C[j]<A[j+1] for j in range(len(L)-1))
def longest_chain(L,a,c):
    """Longest strictly increasing, alternately labelled sequence of proper prefix sums."""
    ev=sorted([(p,0) for p in prefix_sums(L,a)[:-1]]+[(p,1) for p in prefix_sums(L,c)[:-1]])
    best={0:0,1:0}; i=0
    while i<len(ev):
        j=i; labs=set()
        while j<len(ev) and ev[j][0]==ev[i][0]: labs.add(ev[j][1]); j+=1
        new=dict(best)
        for lab in labs: new[lab]=max(best[lab],best[1-lab]+1)
        best=new; i=j
    return max(best.values())
def random_balanced(L,rng,den=60):
    k=len(L)
    while True:
        al=[Fr(rng.randint(1,den-1),den) for _ in L]; be=[Fr(rng.randint(1,den-1),den) for _ in L]
        f=sum(l*x for l,x in zip(L,al))/sum(l*x for l,x in zip(L,be)); be=[x*f for x in be]
        if all(0<x<1 for x in be) and all(x!=y for x,y in zip(al,be)): return al,be
def necessity(L,al,be,rng):
    """Checks the claims of 'Every switch forces an increase' on one balanced pair of floors."""
    T=sum(L); k=len(L); bl=blocks(L,al,be); chosen=[]
    A=set(prefix_sums(L,sorted(range(k),key=lambda i:al[i]))[:-1]); C=set(prefix_sums(L,sorted(range(k),key=lambda i:be[i]))[:-1])
    for s,pts in bl:
        z=rng.choice(pts); ln=active(L,al if s>0 else be,z)
        assert 0<ln<T and ln in (A if s>0 else C)        # a proper prefix of the leader's sorted order
        chosen.append(ln)
    assert all(x<y for x,y in zip(chosen,chosen[1:])) and len(bl)-1<=2*k-3
    return len(bl)-1
def inv(L,fl,M0,s):
    """Inverse of z -> z + M0 + E(z) (inventory h(z) = z), exact."""
    pts=sorted(set(fl)|{Fr(0),Fr(1)})
    F=lambda z: z+M0+excess(L,fl,z)
    for lo,hi in zip(pts,pts[1:]):
        if F(lo)<=s<=F(hi): return lo+(s-F(lo))*(hi-lo)/(F(hi)-F(lo))
    raise ValueError
def matched(L,al,be):
    M0=sum(l*x for l,x in zip(L,al)); assert M0==sum(l*x for l,x in zip(L,be))
    F=lambda z: z+M0+excess(L,al,z); G=lambda z: z+M0+excess(L,be,z)
    assert F(Fr(0))==G(Fr(0)) and F(Fr(1))==G(Fr(1))
    pts=sorted(set(al)|set(be)|{Fr(0),Fr(1)}); zs=pts+[(u+v)/2 for u,v in zip(pts,pts[1:])]
    seq_z=[]; seq_s=[]
    for y in sorted(zs):
        s=G(y); x=inv(L,al,M0,s); d=excess(L,al,y)-excess(L,be,y)
        assert (d>0)==(x<y) and (d<0)==(x>y)           # lead at y  <=>  order of the two densities
        assert inv(L,be,M0,s)==y
        if d!=0:
            sg=1 if d>0 else -1
            if not seq_z or seq_z[-1]!=sg: seq_z.append(sg)
            sr=1 if x<y else -1                        # a strictly decreasing readout compares the same way
            if not seq_s or seq_s[-1]!=sr: seq_s.append(sr)
    assert seq_z==seq_s
    return len(seq_z)
if __name__=="__main__":
    rng=random.Random(5); trials=int(sys.argv[1]) if len(sys.argv)>1 else 300
    print("1. Realization (exact arithmetic)")
    L=[2,2,32,32,64,64,64,72,80,129]
    a_vals=[64,72,64,64,2,2,32,80,32,129]; c_vals=[129,32,72,32,2,2,64,64,80,64]
    def to_order(vals):
        pool={}; 
        for i,v in enumerate(L): pool.setdefault(v,[]).append(i)
        return [pool[v].pop(0) for v in vals]
    a,c=to_order(a_vals),to_order(c_vals); assert interlaces(L,a,c)
    r,al,be=check_realization(L,a,c,full_selection(10),"page 6, ten walls"); assert r==17
    m1=matched(L,al,be)
    # a YES instance of Theorem 1: items (4,5,6,4,5,6), b = 15, witness of page 3
    items=[4,5,6,4,5,6]; b=15; m=2; n=4*m; D=30*n; H=10*n+2; X=D*b+H
    P=[X]*n; row=[4,5,6,-b,4,5,6]; Q=[X+D*z+3 for z in row]+[H+3-3*n+1]
    L2=P+Q+[2,2]; idxP=list(range(n)); idxQ=list(range(n,2*n)); two=[2*n,2*n+1]
    a=idxP+two+idxQ[::-1]; c=idxQ+two+idxP; assert interlaces(L2,a,c)
    r,al2,be2=check_realization(L2,a,c,full_selection(len(L2)),"Theorem 1 YES, items (4,5,6)x2"); assert r==2*len(L2)-3
    matched(L2,al2,be2)
    print("2. Fallback 2k - 4 for lists (2, 2, V) with every entry of V above 2")
    def fallback(L3,name):
        k=len(L3); two=[i for i,v in enumerate(L3) if v==2]; V=[i for i,v in enumerate(L3) if v!=2]
        assert len(two)==2 and all(L3[i]>2 for i in V)
        a=two+V; c=[two[0]]+V+[two[1]]
        sel=[(1,1)] if k==2 else [(1,1),(0,2)]+[x for j in range(1,k-2) for x in ((1,1+j),(0,2+j))]+[(1,k-1)]
        r,_,_=check_realization(L3,a,c,sel,name); assert r==2*k-4
    walls26=[18482]*12+[23165,23525,23885,24245,24605,24605,25325,25325,26765,125,125,90,2,2]
    fallback(walls26,"page 7, 26 walls (NO instance)"); fallback([2,2,5,5,5,10],"(2,2,5,5,5,10)"); fallback([2,2],"(2,2)")
    print("3. Upper bound and prefix structure on random balanced floors; maximum by brute force for short lists")
    worst=0
    for L4 in ([2,2,5],[1,1,1],[2,2,5,7],[1,2,3,4],[2,2,5,5,5],[3,3,3,3],[2,2,6,7,9],[1,1,2,3,5]):
        k=len(L4); idx=list(range(k))
        best=max(longest_chain(L4,a,c) for a in itertools.permutations(idx) for c in itertools.permutations(idx))
        att=any(interlaces(L4,a,c) for a in itertools.permutations(idx) for c in itertools.permutations(idx))
        seen=max(necessity(L4,*random_balanced(L4,rng),rng) for _ in range(trials))
        print("  L =",L4,"| interlacing pair exists:",att,"| longest alternating chain",best,"so maximum reversals",best-1,"(2k-3 =",2*k-3,")| most seen in",trials,"random balanced pairs:",seen,flush=True)
        assert seen<=best-1 and (best==2*k-2)==att
    n4=0
    for _ in range(trials):
        k=rng.randint(2,9); L5=[rng.randint(1,12) for _ in range(k)]
        al,be=random_balanced(L5,rng); necessity(L5,al,be,rng); matched(L5,al,be); n4+=1
    print("  further",n4,"random lists of 2 to 9 walls: every leader's active length is a proper prefix sum of its own order, lengths increase strictly, at most 2k-3 reversals; matched-supply comparison agrees at every sample")
    print("All page 12 checks passed.")
