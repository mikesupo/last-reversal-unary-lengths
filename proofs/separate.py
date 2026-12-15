"""An explicit counterexample to the universal converse in Claude's section 7.
No search over long wall orders is used. The wall NO follows from strongWall.
The YES side is checked directly in the original recurrence.
"""
from collections import Counter
from itertools import accumulate,combinations
from stress import build,source,check,verifyu
xs=(13,14,15,16,17,17,19,19,23)
B=51
first=((13,15,23),(13,19,19),(14,14,23))
second=((15,17,19),(16,16,19),(17,17,17))
n,D,H,X,Y,U,L=build(xs,B)
def block(ts):
    return sum((tuple(X+D*x+3 for x in t)+(H+3 if j<2 else H+4-3*n,) for j,t in enumerate(ts)),())
Q1,Q2=block(first),block(second)
P=(X,)*n
a=P+(2,2)+Q2[::-1]
c=Q1+(2,2)+P
w=tuple(z for v in zip(a,c) for z in v)
if __name__=="__main__":
    check(not any(14 in t and sum(t)==B for t in combinations(xs,3)))
    check(source(xs,B) is None)
    check(Counter(sum(first+second,()))==Counter(xs*2))
    check(all(sum(t)==B for t in first+second))
    check(Counter(Q1+Q2)==Counter(Y*2))
    check(Counter(a)!=Counter(L) and Counter(c)!=Counter(L))
    verifyu(L*2,w)
    print("Claude converse. No triple through 14. Source NO. Wall NO by strongWall.")
    print("L =",L)
    print("w =",w)
    print("Residuals =",tuple(accumulate(w,lambda a,b:b-a,initial=0)))
    print("Direct doubled-order check PASS.")
