"""S.A.I.L. draft 0.6. Finite checks, independent of the gap lemmas.
Michael S. Moniz. Python implementation by ChatGPT. Standard library only.
"""
from itertools import combinations_with_replacement, permutations, accumulate
from functools import lru_cache
from collections import Counter

def require(p):
    if not p: raise ArithmeticError("counterexample to the expected result")

def free(L):
    pool = Counter(L + L)
    vals = tuple(sorted(pool))
    @lru_cache(None)
    def visit(c, r):
        if not any(c): return r == 0
        for i, x in enumerate(vals):
            if not c[i]: continue
            t = c[:i] + (c[i] - 1,) + c[i + 1:]
            if (not any(t) or x > r) and visit(t,x-r): return True
        return False
    result = visit(tuple(pool[x] for x in vals),0)
    visit.cache_clear()
    return result

def fixed(L):
    # A full fixed-parity word has one copy of L in each parity class.
    # All non-final residuals must be positive.
    vals = tuple(sorted(set(L)))
    initial = tuple(L.count(x) for x in vals)
    @lru_cache(None)
    def visit(a,c,r):
        if not any(a): return r == 0 and not any(c)
        for i,x in enumerate(vals):
            if a[i] and x > r:
                t = a[:i]+(a[i]-1,)+a[i+1:]
                if visit(c,t,x-r): return True
            if a[i] and x==r and not any(c) and sum(a)==1: return True
        return False
    result = visit(initial,initial,0)
    visit.cache_clear()
    return result

def profile(L):
    # The last sum T is excluded. Read equal sums simultaneously.
    prefixes={tuple(accumulate(p))[:-1] for p in set(permutations(L))}
    best=0
    for u in prefixes:
        for v in prefixes:
            a=c=0
            for x in sorted(set(u)|set(v)):
                a,c=(max(a,c+1) if x in u else a),(max(c,a+1) if x in v else c)
            best=max(a,c,best)
    return best-1

def main():
    n=yes=0
    for d in range(1,7):
        for j in range(1,5):
            for extra in range(3):
                for t in combinations_with_replacement(range(1,5),extra):
                    Z=(d,d)+tuple(d*u for u in t)
                    for g in range(d+1):
                        L=(j*d,j*d+g)+Z
                        answers=fixed(L), free(L)
                        expected=0<g<d
                        if answers!=(expected,expected):raise ArithmeticError((d,j,Z,g,answers))
                        n+=1
                        yes+=int(expected)
    require((n,yes)==(1620,900))
    print("Closed gap interval:",n,"parameter choices,",yes,"YES and",n-yes,"NO in each problem.")
    for x,expected in [(6,4),(7,5),(8,4)]:
        L=(2,2,6,x)
        count=profile(L)
        require(count==expected and fixed(L)==free(L)==(x==7))
        print(L,"fixed",fixed(L),"free",free(L),"maximum reversals from prefix chains",count)
    print("PASS.")

if __name__=='__main__': main()
