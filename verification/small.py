"""Exhaustive controls using original dates and all permutations, including ties."""
import sys
from pathlib import Path
from fractions import Fraction as Q
from itertools import combinations_with_replacement as choose, product, permutations
from random import Random

sys.path.insert(0,str(Path(__file__).resolve().parents[1]/'code'))
from cuts import frontier,plan,robust,d_extremes
from routes import solve
from shared import ordered,together
from prices import certify_prices,cut_value
from evidence import day_permutation


def edge(x,y,h,r):
    return min(((min(x,y)>s)-r)*(max(0,y-s)-max(0,x-s)) for s in range(h+1))


def all_orders(matrix):
    n=len(matrix)
    return [sum(matrix[i][j] for i,j in enumerate(p))for p in permutations(range(n))]


def boxes(X,Y,h,r):
    return min(all_orders([[min(edge(x,y,h,r) for x in range(l,u+1)for y in range(p,q+1))
                      for p,q in Y]for l,u in X]))


def fixed():
    count=0
    vals=list(choose(range(4),3))
    for x,y,h in product(vals,vals,range(3)):
        a,b=d_extremes(x,y,h)
        g=lambda u,v,s:max(v-s,0)-max(u-s,0)
        assert a==min(all_orders([[min(g(u,v,s)for s in range(h+1))for v in y]for u in x]))
        assert b==max(all_orders([[max(g(u,v,s)for s in range(h+1))for v in y]for u in x]))
        for r in (0,Q(1,3),Q(1,2),1):
            expected=min(all_orders([[edge(v,w,h,r) for w in y]for v in x]))
            lo,z=frontier(x,y,h,r)
            assert lo==expected
            assert sum(edge(u,v,h,r)for u,v in plan(x,y,h,z))==lo
            t,v=certify_prices(x,y,h,3,r,z)
            assert cut_value(x,y,3,h,r,t,v)==lo
            count+=1
    # All right endpoints for the r=0 optimizer on an ordinal grid.
    for x,y,h in product(vals,vals,range(3)):
        _,z=frontier(x,y,h,0)
        pairs=plan(x,y,h,z)
        for b in range(h+1,4):
            opt=min(all_orders([[edge(min(v,b),min(w,b),h,0) for w in y] for v in x]))
            assert sum(edge(min(v,b),min(w,b),h,0)for v,w in pairs)==opt
    return count


def varying():
    # Exhaust every nonempty integer interval in 0..2 in each of two records per arm.
    pairs=list(choose(list(choose(range(3),2)),2))
    count=0
    for x,y,h in product(pairs,pairs,range(2)):
        for r in (0,Q(1,2),1):
            val=solve(list(x),list(y),h,2,r)[0]
            assert val==boxes(x,y,h,r),(x,y,h,r)
            count+=1
    rng=Random(72901)
    for i in range(180):
        n=3+i%3;H=rng.randint(3,8);h=rng.randrange(H)
        def gen():
            return [tuple(sorted((rng.randint(0,H),rng.randint(0,H))))for _ in range(n)]
        x=gen();y=gen();r=Q(rng.randint(0,7),7)
        assert solve(x,y,h,H,r)[0]==boxes(x,y,h,r)
        count+=1
    return count


def common():
    tests=equal=diff=0
    g=list(choose(range(5),4))
    windows=[(0,3,2),(1,4,1),(1,3,3)]
    def L(a,b,u,v):
        return (min(b,v)-min(b,u)) if u>a and v>a else 0
    for x,y in product(g,g):
        if sum(t<=1 for t in x)>y.count(4):continue
        costs=[[[w*L(a,b,u,v) for v in y]for u in x]for a,b,w in windows]
        direct=min(all_orders([[sum(F[i][j]for F in costs)for j in range(4)]for i in range(4)]))
        assert ordered(x,y,windows)[0]==direct
        tests+=1
        if x.count(2)>=sum(t<=1 for t in y):
            compatible=sum(min(all_orders(t))for t in costs)==direct
            assert compatible==together(x,y,windows)
            if compatible:equal+=1
            else:diff+=1
    assert diff>0 and equal>0
    return tests,equal,diff


def controls():
    # The three-by-three example gives a unique optimal permutation for
    # each r. Checking endpoints suffices because each cost is affine.
    for h in range(4):
        for r0 in [0,1]:
            a=(0,h+1,h+2)
            b=(0,1,h+2)
            v=all_orders([[edge(x,y,h,r0) for y in b]for x in a])
            assert v.count(min(v))==1 and v[4]==min(v)
    # An unknown whole observation on one side may not split across two partners.
    r=Q(1,2)
    whole=min((edge(0,y,0,r)+edge(10,y,0,r))/2 for y in range(11))
    split=boxes([(0,0),(10,10)],[(0,10),(0,10)],0,r)/2
    assert (whole,split)==(Q(-5,2),Q(-19,4))
    # A common optimizer for all endpoints is not automatic for r > 0.
    def costs(H):
        return all_orders([[edge(min(u,H),min(v,H),2,r) for v in (0,3)] for u in (1,5)])
    assert costs(3)==[0,Q(-1,2)] and costs(5)==[-1,Q(1,2)]
    # Failure of necessity without strict interior controls.
    x,y=(1,5),(0,5)
    tests=[(0,3,1),(1,3,1)]
    assert ordered(x,y,tests)[0]==sum(ordered(x,y,[w])[0]for w in tests)==0
    # A flexible date permits every fixed date in its range.
    xx,yy=[0,1,5],[0,4,6]
    assert all(robust(xx,yy,t,t,6,0)[0]>=robust(xx,yy,0,1,6,0)[0]for t in (0,1))
    # Validate packing of the exact permutation distribution independently.
    from itertools import combinations
    for x in choose(range(4),3):
        for y in choose(range(4),3):
            vals=[sum(g)for g in combinations(x+y,3)]
            assert day_permutation(list(x),list(y))==Q(sum(v<=sum(x)for v in vals),len(vals))


if __name__=='__main__':
    if not __debug__:raise SystemExit("Assertions required")
    print('PASS fixed supports',fixed())
    print('PASS interval samples',varying())
    print('PASS shared assignment, equality and strict incompatibility',common())
    controls()
    print('PASS quantifier counterexamples and 400 exact permutation counts')
