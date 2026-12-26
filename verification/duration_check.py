"""Independent raw-date controls for the two separate fixed-width prices."""
from itertools import product, combinations_with_replacement as choose, permutations
from fractions import Fraction as F
from functools import lru_cache
from pathlib import Path
from random import Random
import csv,sys
ROOT=Path(__file__).resolve().parents[1]
sys.path.insert(0,str(ROOT/'code'))
from duration_dual import certify


@lru_cache(maxsize=25000)
def raw(x,y,h,w,mode):
    if mode=='real':
        shifts={0,h}|{t for t in (x,y,x-w,y-w)if 0<=t<=h}
    elif mode=='integer':shifts=range(h+1)
    elif mode=='endpoints':shifts={0,h}
    else:raise ValueError('bad start set')
    states=[]
    for s in shifts:
        delta=min(max(y,s),s+w)-min(max(x,s),s+w)
        joint=delta if min(x,y)>s else 0
        states.append((joint,delta-joint))
        if mode=='real' and s>0:
            joint=delta if min(x,y)>=s else 0
            states.append((joint,delta-joint))
    return min(j for j,e in states),max(e for j,e in states)


def verify(x,y,h,w,mode,q):
    n=len(x)
    for i,j in product(range(n),repeat=2):
        m,e=raw(x[i],y[j],h,w,mode)
        assert q['my'][j]-q['mx'][i]<=m and q['ex'][i]+q['ey'][j]>=e
    if n<=4:
        vals=[[raw(a,b,h,w,mode)for b in y]for a in x]
        orders=tuple(permutations(range(n)))
        assert min(sum(vals[i][j][0]for i,j in enumerate(p))for p in orders)==q['M']
        assert max(sum(vals[i][j][1]for i,j in enumerate(p))for p in orders)==q['D']-q['M']


def small():
    passed=other=total=0
    for w in (1,2,3):
        for h in range(w+1):
            v=list(choose(range(h+w+1),3))
            for x,y in product(v,repeat=2):
                original=sum(t<=h for t in x)<=y.count(w+h)
                for mode in ('integer','real','endpoints'):
                    total+=1
                    z=certify(x,y,h,w,mode)
                    if z is None:
                        assert not original
                        continue
                    verify(x,y,h,w,mode,z)
                    other+=int(not original)
                    passed+=1
    rng=Random(921670)
    for i in range(300):
        w=F(rng.randrange(1,13),3)
        h=F(rng.randrange(5),4)*w
        n=rng.randrange(2,7)
        x=sorted(F(rng.randrange(9),8)*(w+h) for j in range(n))
        m=sum(t<=h for t in x)
        y=sorted(F(rng.randrange(9),8)*(w+h) for j in range(n-m))+[w+h]*m
        for mode in ('real','endpoints'):
            z=certify(x,y,h,w,mode)
            assert z is not None
            verify(x,y,h,w,mode,z)
    assert other>0
    # Without an assumption, simultaneous attainment can also fail.
    # With h=2,w=4 one permutation has (inf M, sup E)=(-1,0)
    # and the other (0,1). The joint objective cannot meet both extrema.
    for mode in ('integer','real','endpoints'):
        assert certify([0,5],[0,4],2,4,mode)is None
        pairs=[tuple(map(sum,zip(*(raw(u,v,2,4,mode)for u,v in zip((0,5),y)))))
               for y in ((0,4),(4,0))]
        assert pairs==[(-1,0),(0,1)]
    print('PASS',passed,'certified of',total,'small inputs,',other,
          'beyond the original late mass rule, plus 600 fractional checks')


def read(name):
    with (ROOT/name).open()as f:return list(csv.DictReader(f))


def observed():
    groups=read('inputs/ages.csv')
    table=read('results/duration_prices.csv')
    totals=read('results/duration_dual.csv')
    primary=read('results/width.csv')
    assert len(table)==360 and len(totals)==6
    def ages(g):return sorted(min(max(int(r['day'])-720,0),194)for r in groups if r['group']==g for _ in range(int(r['frequency'])))
    for r in totals:
        s,mode=r['sex'],r['mode']
        a=[e for e in table if e['sex']==s and e['mode']==mode]
        old,=[t for t in primary if t['sex']==s and t['dates']==mode]
        x,y=ages('A'+s),ages('A'+s+'D')
        assert x==[int(e['x'])for e in a] and y==[int(e['y'])for e in a]
        q={k:[int(e[t])for e in a]for k,t in [('mx','control_M'),('my','treated_M'),('ex','control_E'),('ey','treated_E')]}
        verify(x,y,24,170,mode,q)
        assert int(old['M'])==int(r['M'])==sum(q['my'])-sum(q['mx'])
        assert int(old['D'])==int(r['D'])==int(r['M'])+sum(q['ex'])+sum(q['ey'])
    print('PASS 21600 recorded-atom prices with two bounds on every edge')


if __name__=='__main__':
    if not __debug__:raise SystemExit('Assertions required')
    small()
    observed()
