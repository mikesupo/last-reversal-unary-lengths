"""Independently check parameters, item multiplicities and the final target.
The Lean encoder is executed separately from the proof. Python 3.10+.
"""
from itertools import combinations_with_replacement as multi
from pathlib import Path
from collections import Counter
from json import loads
from sys import argv,path

def cases():
    for m,cap in [(1,30),(2,27),(3,15)]:
        for b in range(3,cap+1):
            for xs in multi(range(b//4+1,(b+1)//2),3*m):
                if sum(xs)==m*b:yield b,xs
    yield 51,(13,14,15,16,17,17,19,19,23)
    for m in (4,5,8,64):
        yield 15,(6,4,5)*m

def check(ok,what):
    if not ok:raise RuntimeError(what)

def main():
    mode,base=argv[1:3]
    src=list(cases())
    check(len(src)==289 and len(set(src))==289,'source count')
    if mode=='write':
        Path('compare_input.txt').write_text(''.join(' '.join(map(str,[b,*a]))+'\n' for b,a in src),encoding='utf8',newline='\n')
        return
    if mode!='check':raise ValueError(mode)
    path.insert(0,str(Path(base).resolve()))
    from doubled_unary import make
    lines=Path('lean_output.txt').read_text(encoding='utf8').splitlines()
    check(len(lines)==len(src),'wrong number of output lists')
    odd=total=largest=0
    for j,((b0,raw),line) in enumerate(zip(src,lines)):
        vals,items,aux,output=map(loads,line.split('|'))
        xs,b,m,B,M,_,A,_,n,D,H,X,_,L=make(raw,b0)
        m0=len(raw)//3
        odd+=m0%2
        rmax=8*m0
        bmax=16*100*3000*(b0+1)*(14*rmax**3+rmax**2)+240*b0
        nmax=53*m0
        xmax=30*nmax*bmax+10*nmax+2
        markmax=4*nmax*xmax+10
        check(vals==[m,b,M,B,n,D,H,X,markmax],('parameters',j))
        check(items==list(xs),('padding',j))
        check(Counter(aux)==Counter(A),('auxiliary inventory',j))
        check(Counter(output)==Counter(L+L),('final inventory',j))
        check(len(output)==106*m+4 and output.count(2)==4 and all(x==2 or x>4 for x in output),('shape',j))
        check(sum(output)==4*n*X+10<=markmax,('size',j))
        largest=max(largest,len(output))
        total+=len(output)
    print('Encoder agreement on 284 archived inputs and five additional controls.')
    print(len(src),'inputs,',odd,'odd before padding,',len(src)-odd,'even,',total,'target entries, largest list',largest)
    print('Padded inputs, numerical parameters, both inventories, shape and polynomial bound matched.')
    print('Comparison is by multiset. Lean groups by index. Python groups by item type.')
    print('PASS.')
if __name__=='__main__':main()
