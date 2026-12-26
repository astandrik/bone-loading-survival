"""Slow controls for the fixed-duration proof and the fractional budget example.

For small samples enumerate every permutation and take the best start directly
for each edge. For the data, check witnesses and the price inequalities from raw
ages only. With --dense additionally solve full assignment problems in SciPy.
"""
import csv,sys
from pathlib import Path
from functools import lru_cache
from itertools import permutations,product,combinations_with_replacement
from fractions import Fraction as Q
from random import Random

BASE=Path(__file__).resolve().parents[1]
sys.path.insert(0,str(BASE/'code'))


def read(name):
    with (BASE/name).open()as f:return list(csv.DictReader(f))


def age(x,s,w):return min(w,max(x-s,0))


def triple(x,y,s,w,left):
    D=age(y,s,w)-age(x,s,w)
    both=(x>=s and y>=s) if left else (x>s and y>s)
    M=D*int(both)
    return M,D,2*M-D


@lru_cache(None)
def costs(x,y,h,w,kind):
    choices=([0,h]if kind=='endpoints' else range(h+1))
    out=[triple(x,y,s,w,left)for s in choices
         for left in ([True,False]if s and kind=='real'else [False])]
    return min(a for a,b,c in out),min(a-b for a,b,c in out),min(c for a,b,c in out)


def small():
    from width import merge_plan
    count=0
    def compare(x,y,h,w):
        nonlocal count
        for kind in ('real','integer','endpoints'):
            M,D,_,_=merge_plan(list(x),list(y),h,w,kind)
            possibilities=[[costs(t,u,h,w,kind)for t,u in zip(x,p)] for p in permutations(y)]
            direct=tuple(min(sum(e[j]for e in plan)for plan in possibilities)for j in range(3))
            assert direct==(M,M-D,2*M-D),(x,y,h,w,kind,direct,M,D)
            count+=1
    for w,h in [(2,0),(2,1),(2,2),(3,1)]:
        choices=list(combinations_with_replacement(range(h+w+1),3))
        for x,y in product(choices,repeat=2):
            if sum(t<=h for t in x)<=y.count(h+w):compare(x,y,h,w)
    rng=Random(726901)
    for _ in range(200):
        n=rng.randint(2,5);w=rng.randint(1,9);h=rng.randint(0,w)
        x=sorted(rng.randint(0,h+w)for _ in range(n));m=sum(t<=h for t in x)
        y=sorted([rng.randint(0,h+w)for _ in range(n-m)]+[h+w]*m)
        compare(x,y,h,w)
    # Strict entry makes the real infimum unattainable at a boundary.
    assert costs(4,1,2,2,'real')[0]==-2
    assert costs(4,1,2,2,'integer')[0]==-1
    print('PASS',count,'small ordered-merge comparisons, three objectives each')


def empirical(dense=False):
    if dense:
        import numpy as np
        from direct import check
    inputs=read('inputs/ages.csv')
    def group(lab):
        return sorted(int(r['day'])for r in inputs if r['group']==lab for _ in range(int(r['frequency'])))
    rows=read('results/width_plan.csv');H=24;w=170
    assert len(rows)==360
    comparisons=0
    for row in read('results/width.csv'):
        s=row['sex'];kind=row['dates']
        x=group('A'+s);y=group('A'+s+'D')
        z=[v for v in rows if v['sex']==s and v['dates']==kind]
        for field in ('control_slot','loaded_slot'):assert sorted(int(p[field])for p in z)==list(range(1,61))
        M=D=0
        for p in z:
            a,b,start,end=(int(p[k])for k in ('control','loaded','start','end'))
            assert a==x[int(p['control_slot'])-1] and b==y[int(p['loaded_slot'])-1]
            assert 720<=start<=744 and end==start+w
            left=p['side']=='left'
            if left:assert kind=='real' and start>720
            if kind=='endpoints':assert start in [720,744]
            m,d,c=triple(a,b,start,w,left);M+=m;D+=d
        assert (M,D)==(int(row['M']),int(row['D']))
        assert sum(age(t,744,w)for t in y)-sum(age(t,720,w)for t in x)==int(row['D_floor'])>0
        if dense:
            matrix=np.array([[costs(a-720,b-720,H,w,kind)for b in y]for a in x],dtype=np.int64)
            assert tuple(check(matrix[:,:,k])[0]for k in range(3))==(M,M-D,2*M-D)
            comparisons+=3
    # Check the dual certificate directly on all original observed ages.
    x,y=group('AF'),group('AFD')
    import re
    source=(BASE/'formal/Budget.lean').read_text()
    for name,a in [('control',x),('loaded',y)]:
        values=source.split('def '+name+' : List Int :=')[1].split(']')[0]
        assert [int(t)for t in re.findall('[0-9]+',values)]==[age(t,720,194)for t in a]
    for t,lam,base in [(74,273,528),(30,317,572)]:
        P=lambda u:t if u<=720 else min(u,890)-720
        def Qx(u):
            if u<=720:return 340
            if u<=744:return 340-lam
            return max(min(u,890)-720,720+t-u)
        assert sum(P(u)for u in y)-sum(Qx(u)for u in x)==base
        for a,b in product(set(x),set(y)):
            for start in range(720,745):
                for left in ([False,True]if start>720 else [False]):
                    c=triple(a,b,start,w,left)[2]
                    assert c>=P(b)-Qx(a)-lam*int(start>720)
    points=read('results/budget.csv')
    assert len(points)==3
    for i,row in enumerate(points):
        moved=set(int(t)for t in row['delayed_controls'].split())
        assert len(moved)==i==int(row['slots'])
        order=[k for k,v in enumerate(x)if v<=720 or v in moved]
        # Put the earliest DTAL age opposite the first unused control.
        order+=[k for k in reversed(range(60))if k not in order]
        states=[triple(x[k],t,744 if x[k] in moved else 720,w,False)
                for k,t in zip(order,reversed(y))]
        assert tuple(map(sum,zip(*states)))==tuple(int(row[k])for k in ('M','D','margin'))
    assert Q(255,255+18)*2+Q(18,255+18)==60*Q(44,1365)
    assert Q(18,273)*int(points[1]['margin'])+Q(255,273)*int(points[2]['margin'])==0
    print('PASS fixed-duration plans and all delay-budget inequalities',comparisons,'dense checks')


if __name__=='__main__':
    if not __debug__:raise SystemExit('Assertions required')
    small()
    empirical('--dense' in sys.argv)
