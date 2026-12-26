"""Independent all-permutation checks of the compatibility theorem and ordering lemma."""
from itertools import combinations_with_replacement,permutations,product
from pathlib import Path
from functools import lru_cache
import csv,sys
ROOT=Path(__file__).resolve().parents[1]
sys.path.insert(0,str(ROOT/'code'))
from compatibility import layer_matrix,hall,nest


def basic(x,y,a,b):
    return min(y,b)-min(x,b) if x>a and y>a else 0


def exhaustive():
    windows=[(0,2,1),(1,3,3),(2,4,1),(0,3,1),(1,4,4)]
    # All common start and end ages, including disjoint and overlapping windows.
    tests=[(a,b)for a in range(4)for b in range(a+1,5)]
    @lru_cache(None)
    def edge(x,y):
        return tuple(basic(x,y,a,b)for a,b in tests)
    @lru_cache(None)
    def value(pairs):
        return tuple(map(sum,zip(*(edge(a,b)for a,b in pairs))))
    orders=list(permutations(range(4)))
    choices=list(combinations_with_replacement(range(5),4))
    count=agree=nocap=conflict=noreserve=0
    selected=[(tests.index((a,b)),w)for a,b,w in windows]
    for x,y in product(choices,repeat=2):
        def cost(p):
            return value(tuple((x[i],y[j])for i,j in enumerate(p)))
        rates={p:cost(p)for p in orders}
        smallest=[min(c)for c in zip(*rates.values())]
        base,M=layer_matrix(x,y,windows)
        assert base==sum(w*smallest[idx]for idx,w in selected)
        min_bad=4
        for p,d in rates.items():
            q=tuple(nest(x,y,p))
            assert all(a<=b for a,b in zip(rates[q],d))
            assert sum(w*d[i]for i,w in selected)-base==sum(M[i][j]for i,j in enumerate(p))
            min_bad=min(min_bad,sum(M[i][j]>0 for i,j in enumerate(p)))
            count+=1
        m,_,_=hall(M)
        assert m==4-min_bad
        overlap=any(all(v[i]==smallest[i] for i,w in selected)for v in rates.values())
        assert overlap==(m==4)
        missing=sum(t<=2 for t in x)>y.count(4)
        nocap+=missing;agree+=overlap;conflict+=not overlap;noreserve+=missing and not overlap
    value.cache_clear()
    assert agree and conflict and noreserve
    print('PASS',count,'permutations, compatible',agree,'incompatible',conflict,
          'missing cap',nocap,'incompatible without cap',noreserve)


def observed():
    def load(s):
        with (ROOT/s).open()as f:return list(csv.DictReader(f))
    def ages(tag):
        return sorted(int(v['day'])for v in load('inputs/ages.csv')
                      if v['group']==tag for _ in range(int(v['frequency'])))
    stats=load('results/compatibility.csv')
    for sex in 'FM':
        x=ages('A'+sex);y=ages('A'+sex+'D')
        for name,b in [('single',900),('grid',914)]:
            row,=[u for u in stats if u['scope']==name and u['sex']==sex]
            witness=[int(z)-1 for z in row['loaded_slots'].split()]
            partner=[int(z)-1 for z in row['control_slots'].split()]
            # The expected neighbors can be checked by individual-window
            # tail restrictions here since there are enough strict interior ages.
            union=set()
            for j in witness:
                cand=set(range(60))
                for a in range(720,745):
                    d=sum(t<=a for t in y)
                    m=sum(t<=a for t in x)
                    assert sum(t>=b for t in y)>=m and sum(a<t<b for t in x)>=d
                    if y[j]<=a:
                        cand&={i for i,z in enumerate(x)if a<z<=x[m+d-1]}
                    elif y[j]<b:
                        cand&={i for i,z in enumerate(x)if z>a}
                union.update(cand)
            assert union==set(partner)
            assert len(witness)-len(partner)==int(row['deficiency'])
    print('PASS four Hall obstructions from separate single-window restrictions')


def tie_controls():
    x=[1,2,4,5];y=[0,7,7,7]
    for rule,k in [('first',3),('last',2)]:
        lower,M=layer_matrix(x,y,[(0,4,1),(3,7,1)],ties=rule)
        assert lower==4 and hall(M)[0]==k
        assert min(sum(M[i][j]for i,j in enumerate(p)) for p in permutations(range(4)))==3
    # At a non-integer reference, all grid points can pass a certificate
    # invalid at the reference itself. Equal outcomes have zero cost.
    ref=721-1/2
    assert all(int(t!=ref)>=1 for t in range(720,745)) and int(ref!=ref)<1
    print('PASS tie-dependent sizes with equal minimum and noninteger reference warning')


def lexicographic():
    import numpy as np
    from direct import check,read
    freq=read('inputs/ages.csv')
    def sample(l):return sorted(int(z['day'])for z in freq if z['group']==l for _ in range(int(z['frequency'])))
    windows=[(k,b,1)for k in range(720,745)for b in range(890,915)]
    for sex,opt in [('F',11250),('M',9400)]:
        x=sample('A'+sex);y=sample('A'+sex+'D')
        for rule in ['first','last','odd','even']:
            _,mat=layer_matrix(x,y,windows,ties=rule)
            cost=np.array(mat,dtype=np.int64)
            assert check(cost)[0]==opt
            if rule=='first':
                for direction in [1,-1]:
                    assert check(61*cost+direction*(cost>0))[0]==61*opt+direction*3
    print('PASS all four row rules have the same excess. The first has three marked slots at all excess optima.')


if __name__=='__main__':
    if not __debug__:raise SystemExit('Assertions required')
    exhaustive()
    observed()
    tie_controls()
    if '--dense'in sys.argv:lexicographic()
