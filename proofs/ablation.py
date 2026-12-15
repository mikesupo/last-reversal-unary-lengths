"""Replay of the control suggested in Claude's Unary 01 report.
Only the special reset is changed. The target search sees the full multiset.
"""
from itertools import combinations_with_replacement
from stress import build,check,find,source,verifyw
if __name__=="__main__":
    total=bad=0
    for m,cap in [(2,19),(3,15)]:
        for b in range(7,cap+1):
            for xs in combinations_with_replacement(range(b//4+1,(b+1)//2),3*m):
                if sum(xs)!=m*b or source(xs,b) is not None:continue
                n,D,H,X,Y,U,L=build(xs,b)
                check(L[-3]==H+4-3*n)
                altered=L[:-3]+(H+4,2,2)
                total+=1
                witness=find(altered)
                if witness is not None:
                    verifyw(altered,*witness)
                    bad+=1
                    if bad==1:print("First false positive",xs,"target",b,"orders",witness)
                else:
                    print("No false positive for",xs,b)
    print("Removing the -3n shift. False positives",bad,"of",total,"NO cases in Claude's two stated ranges.")
    check((bad,total)==(11,11))
