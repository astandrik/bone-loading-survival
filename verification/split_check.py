"""Test the new fixed-duration solution directly, without relying on the older merge as oracle."""
from fractions import Fraction as F
from functools import lru_cache
from itertools import combinations_with_replacement as sorted_sets, permutations,product
from pathlib import Path
from random import Random
import csv,sys
ROOT=Path(__file__).resolve().parents[1]
sys.path.insert(0,str(ROOT/'code'))
from split import residual,solve


def check_split(T,A,B,exhaustive):
    v,q,base,levels,gains=residual(T,A,B)
    n=len(T);r=len(B)
    # Direct maximum with precisely k uncapped right rewards.
    # All assignments are enumerated on the small supports.
    values=[]
    for k in range(r+1):
        scores=sorted([max([0,*T,*A,*B])]*k+list(A)+[0]*(r-k))
        direct=sum(min(t,s)for t,s in zip(sorted(T),scores))-sum(sorted(B)[:k])
        if exhaustive:
            assert direct==max(sum(min(t,a)for t,a in zip(p,A))+sum(p[len(A):len(A)+k])
                               for p in permutations(T))-sum(sorted(B)[:k])
        values.append(direct)
    assert base==values[0] and gains==[b-a for a,b in zip(values,values[1:])]
    assert v==max(values) and q==values.index(v)
    if exhaustive:
        raw=max(sum(min(t,a)for t,a in zip(p,A))+
                sum(max(0,t-b)for t,b in zip(p[len(A):],B))for p in permutations(T))
        assert raw==v
    knots=sorted({0,*T,*A})
    for i,L in enumerate(levels,1):
        check=0
        for a,b in zip(knots,knots[1:]):
            middle=F(a+b,2)
            if sum(t>middle for t in T)-sum(t>middle for t in A)>=i:check+=b-a
        assert check==L


def rank_cases():
    total=0
    for n,h in [(0,3),(1,3),(2,4),(3,3),(4,3),(5,2)]:
        for size in range(n+1):
            for T,A,B in product(*(sorted_sets(range(h+1),k)for k in (n,size,n-size))):
                check_split(T,A,B,True)
                total+=1
    rng=Random(902710)
    for _ in range(180):
        n=rng.randrange(1,25);d=rng.randrange(n+1)
        def rand(k):return [F(rng.randrange(0,20),rng.randrange(1,10))for i in range(k)]
        check_split(rand(n),rand(d),rand(n-d),False)
    return total


def direct_states(x,y,h,w,kind):
    points={0,h}
    if kind=='real':
        points.update(z for z in (x,y,x-w,y-w) if 0<=z<=h)
    if kind=='integer':points.update(range(h+1))
    for s in points:
        diff=min(w,max(y-s,0))-min(w,max(x-s,0))
        yield diff if min(x,y)>s else 0,diff
        if kind=='real'and s:
            yield diff if min(x,y)>=s else 0,diff


def assignments(x,y,h,w,kind):
    n=len(x)
    raw=[[list(direct_states(a,b,h,w,kind))for b in y]for a in x]
    def each(R):
        # Fraction R is a *pair* of integer multipliers for M and D-M.
        p,q=R
        penalties=[[min(p*m-q*(d-m)for m,d in slot)for slot in line]for line in raw]
        return min(sum(penalties[i][j]for i,j in enumerate(order))
                   for order in permutations(range(n)))
    return tuple(each(pair)for pair in [(1,0),(0,1),(1,1),(4,3)])


def age_cases():
    rng=Random(2026122609)
    ncases=0
    for w,h in [(2,0),(2,1),(2,2),(3,1)]:
        sets=list(sorted_sets(range(w+h+1),3))
        for x,y in product(sets,repeat=2):
            if sum(z<=h for z in x)>y.count(w+h):continue
            for kind in ('real','integer','endpoints'):
                M,D,*_=solve(x,y,h,w,kind)
                assert assignments(x,y,h,w,kind)==(M,M-D,2*M-D,7*M-3*D)
                ncases+=1
    for _ in range(225):
        n=rng.randint(1,5);w=F(rng.randint(1,13),rng.randint(1,5));h=w*F(rng.randint(0,4),4)
        def sample(k):
            return sorted((w+h)*F(rng.randrange(13),12) for i in range(k))
        x=sample(n);m=sum(t<=h for t in x)
        y=sample(n-m)+[w+h]*m
        for mode in ('real','endpoints'):
            M,D,*_=solve(x,y,h,w,mode)
            assert assignments(x,y,h,w,mode)==(M,M-D,2*M-D,7*M-3*D)
            ncases+=1
    return ncases


def observed():
    with (ROOT/'results/width.csv').open()as f:old=list(csv.DictReader(f))
    with (ROOT/'results/split.csv').open()as f:new=list(csv.DictReader(f))
    assert len(old)==len(new)==6
    for r in new:
        u,=[s for s in old if s['sex']==r['sex'] and s['dates']==r['mode']]
        assert (r['M'],r['D'],r['saving'])==(u['M'],u['D'],u['gain'])


if __name__=='__main__':
    if not __debug__:raise SystemExit('Enable assertions')
    print('PASS raw residual maxima and every active count on',rank_cases(),'small instances plus 180 rational cases')
    print('PASS',age_cases(),'age models with direct minimization, four objectives each')
    observed()
    print('PASS exact replay of all six published-data rows against the merge computation')
