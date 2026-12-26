"""Checks on transformed trimming, signs, boundaries, ties and timing direction."""
from fractions import Fraction as Q
from itertools import combinations_with_replacement,permutations,product
from pathlib import Path
import csv
import sys
ROOT=Path(__file__).resolve().parents[1]
sys.path.insert(0,str(ROOT/'code'))
from cuts import frontier


def sample():
    # Compare three formulas with a direct enumeration. Work in units twice
    # the original at half and otherwise in units of the rational denominator.
    total=applicable=removed=0
    for H,h,n in [(3,0,3),(3,1,3),(3,2,3),(4,1,3),(4,2,4),(4,3,3)]:
        pairs=list(combinations_with_replacement(range(H+1),n))
        perms=list(permutations(range(n)))
        events=list(product(range(H+1),repeat=2))
        def states(a,b):
            for s in range(h+1):
                diff=max(0,b-s)-max(0,a-s)
                yield (diff if min(a,b)>s else 0),diff
        raw={k:list(states(*k))for k in events}
        floors={k:min(d for j,d in raw[k])for k in events}
        ratios=[Q(),Q(1,2),Q(3,7),Q(1)]
        costs={r:{k:min(j*r.denominator-r.numerator*d for j,d in raw[k])for k in events}for r in ratios}
        for x,y in product(pairs,repeat=2):
            d=y.count(0);m=sum(t<=h for t in x);N=n-d
            D=sum(y)-sum(x)
            floor=min(sum(floors[x[i],y[j]]for i,j in enumerate(p))for p in perms)
            for r in ratios:
                p=r.numerator;k=r.denominator
                z=[k*x[i+d]-p*min(x[i+d],h)+p*min(x[i],h)for i in range(N)]
                assert sorted(z)==z
                profile=-p*(D+sum(min(t,h)for t in x[N:]))+min(
                    k*sum(y[d:d+q])-sum(z[N-q:]) for q in range(max(0,N-m),N+1))
                direct=min(sum(costs[r][x[i],y[j]]for i,j in enumerate(pi))for pi in perms)
                assert profile==direct==k*frontier(x,y,h,r)[0]
                total+=1
                if floor<=0:continue
                applicable+=1
                S=sum(y[d:n-m])-sum(x[m+d:])
                T=D+d*h
                assert (direct>0)==(m+d<n and k*S>p*T)
                if direct>0:
                    assert direct==k*S-p*T
                    if y.count(H)<m:removed+=1
    assert removed>0
    print('PASS transformed trimming',total,'positive denominator',applicable,
          'positive certificates without late-count condition',removed)


def boundary():
    # The real closed interval [0,1] can yield strict positivity at every
    # completion despite a zero infimum. Include the limiting sequence.
    for z in [Q(),Q(1),Q(1,100),Q(1,1000000)]:
        v=frontier([0,1,1,1],[z,3,3,3],0,Q(1,2))[0]
        assert v==(z/2 if z>0 else 1)
    # On a one-step final grid the three-label lower bound need not hold.
    for h in range(4):
        H=h+1
        for x,y in product(range(H+1),repeat=2):
            direct=min((int(min(x,y)>s))*(max(0,y-s)-max(0,x-s))for s in range(h+1))
            assert direct==min(0,(y if y>0 else H)-x)
    print('PASS strict-limit example and four one-step grids')


def one_sided():
    import numpy as np
    from direct import check,read
    freq=read('inputs/ages.csv')
    def series(tag):
        return np.array(sorted(int(i['day'])for i in freq if i['group']==tag for _ in range(int(i['frequency']))))
    def value(x,y,l,u,lo,hi,no_equal):
        z=np.full((60,60),10**6,dtype=np.int64)
        for s in range(l,u+1):
            for i,j in product(range(lo,hi+1),repeat=2):
                a=x[:,None]+i;b=y[None,:]+j
                d=np.clip(b-s,0,900-s)-np.clip(a-s,0,900-s)
                c=np.where(np.minimum(a,b)>s,d,-d)
                if no_equal:c=np.where((a==s)|(b==s),10**6,c)
                np.minimum(z,c,out=z)
        return check(z)[0]
    cases=read('results/asymmetric.csv')
    for case in cases:
        x=series('A'+case['sex']);y=series('A'+case['sex']+'D')
        l,u,lo,hi=[int(case[i])for i in ('start','latest','lo','hi')]
        assert value(x,y,l,u,lo,hi,False)==int(case['margin'])
    assert len(cases)==36
    assert value(series('AF'),series('AFD'),720,744,-2,2,True)==-3
    print('PASS dense direct date enumeration, 36 asymmetric rows and tie-free two-day counterexample')


if __name__=='__main__':
    if not __debug__:raise SystemExit('Assertions required')
    sample()
    boundary()
    if '--dense'in sys.argv:one_sided()
