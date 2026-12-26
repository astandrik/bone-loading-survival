"""Small counterexamples and sharpness checks from the second round of review."""
import csv
from pathlib import Path
from collections import Counter
from fractions import Fraction as F
from itertools import permutations,product
import sys
ROOT=Path(__file__).resolve().parents[1]
sys.path.insert(0,str(ROOT/'code'))
from order import project
from order_check import grid
from duration_dual import certify,level_prices
from width_check import triple
from split import solve


def orders():
    first=Counter({(0,0):1,(1,2):1,(2,1):1})
    second=Counter({(0,1):1,(1,2):1,(2,0):1})
    q=project(second)
    assert q==Counter({(0,2):1,(1,0):1,(2,1):1})
    assert project(first)==first and project(q)==q
    g=[grid(p,[0,1,2])for p in (first,second,project(first),q)]
    assert all(g[0][k]<=g[1][k]for k in g[0])
    assert [z[1,2]for z in g]==[0,1,0,-1]
    # Further exchange with one enclosing loss, across all layers.
    n=0
    for v,x,y,u in product(range(7),repeat=4):
        if not v<=x<y<=u:continue
        before=grid(Counter([(x,y),(u,v)]),list(range(7)))
        after=grid(Counter([(x,v),(u,y)]),list(range(7)))
        assert all(after[k]<=before[k]for k in before)
        n+=1
    assert n>0
    # A common optimum is a distinct property.
    assert [[sum(triple(x,y,s,4-s,False)[0]for x,y in zip([1,3],p))for s in [0,1]]
            for p in [(0,4),(4,0)]]==[[1,1],[3,0]]
    print('PASS non-isotonicity, incompatible optima and',n,'enclosing loss exchanges')


def direct(x,y,h,w,mode):
    plan=[]
    for p in permutations(y):
        slots=[]
        for i,j in zip(x,p):
            starts=range(h+1) if mode!='endpoints'else (0,h)
            edges=[triple(i,j,s,w,left)for s in starts
                   for left in ([False,True] if mode=='real'and s else [False])]
            slots.append((min(z[0]for z in edges),max(z[1]-z[0]for z in edges),
                          min(z[2]for z in edges)))
        plan.append(tuple(map(sum,zip(*slots))))
    return min(p[0]for p in plan),max(p[1]for p in plan),min(p[2]for p in plan)


def reserves():
    for mode in ('integer','real','endpoints'):
        assert direct([0,2],[1,5],2,3,mode)==(-1,4,-4)
        assert certify([0,2],[1,5],2,3,mode) is None
    # h>w: the rule that both shifts preserve entry for y>w fails.
    assert direct([0,3],[2,3],2,1,'endpoints')[0]==0
    try:solve([0,3],[2,3],2,1,'endpoints')
    except ValueError:pass
    else:raise AssertionError('invalid domain accepted')
    # Guard and strict set need not overlap, even if each has length one.
    price,tau,saving,k=level_prices([2],[1],[],2,1)
    assert (price(1),tau,saving,k)==(1,2,1,0)
    assert certify([0,3,4],[0,2,3],2,2,'integer') is None
    assert direct([0,3,4],[0,2,3],2,2,'integer')[0]==-2
    # Replacing h by the earliest shift really is needed with a weaker reserve.
    sample=certify([1,3],[4,5],2,4,'integer')
    assert sample and sample['slots'][0][2]==1
    assert triple(1,5,2,4,False)[1]<triple(1,5,1,4,False)[1]
    print('PASS 3 missing-reserve examples, invalid width, required union and earliest shift')


def slopes():
    # Direct one-sided tail sums. The record duplicated on each side
    # of the split is calculated afresh from the raw frequencies.
    with (ROOT/'inputs/ages.csv').open()as f:data=list(csv.DictReader(f))
    with (ROOT/'results/slopes.csv').open()as f:rows=list(csv.DictReader(f))
    def ages(g):return sorted(int(r['day'])for r in data if r['group']==g for _ in range(int(r['frequency'])))
    x,y=ages('AF'),ages('AFD')
    assert len(rows)==4
    for r in rows:
        l,u=int(r['start']),int(r['latest'])
        m=sum(v<=u for v in x);d=sum(v<=l for v in y)
        floor=-(900-u)*(1-F(r['r']))
        assert (floor+x[m+d-1]-u,floor+x[m+d]-u)==(F(r['left_slope']),F(r['right_slope']))
    print('PASS four one-sided derivatives, each with a slope change of eleven days')


if __name__=='__main__':
    if not __debug__:raise SystemExit('Assertions required')
    orders()
    reserves()
    slopes()
