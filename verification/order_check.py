"""Raw ordered triangular events, exact weights, projection and controls."""
from collections import Counter
from fractions import Fraction as F
from itertools import combinations_with_replacement as choose, product, permutations
from random import Random
from pathlib import Path
import sys
ROOT=Path(__file__).resolve().parents[1]
sys.path.insert(0,str(ROOT/'code'))
from order import project,data


def ordered(pi):
    edges=[e for e in pi if pi[e]]
    for x,y in edges:
        for a,b in edges:
            if x<a and ((x<y and a<b and y<b)or (y<=x and b<=a and b<y)):
                return False
    return True


def grid(pi,ages):
    # A suffix starting at index k also represents a closed cut at the kth age.
    n=len(ages);rank={t:i for i,t in enumerate(ages)}
    v=[[0]*(n+1) for _ in range(n+1)]
    for (x,y),w in pi.items():v[rank[x]][rank[y]]+=w
    for i in range(n-1,-1,-1):
        for j in range(n-1,-1,-1):
            v[i][j]+=v[i+1][j]+v[i][j+1]-v[i+1][j+1]
    return {(i,j):v[i][j]-v[j][i]for i in range(n+1)for j in range(i,n+1)}


def raw(pi,age):
    return [sum(w for (x,y),w in pi.items()if x==age),
            sum(w for (x,y),w in pi.items()if y==age)]


def check(pi,whole=False):
    q=project(pi)
    ages=sorted({x for e in pi for x in e})
    assert all(raw(pi,t)==raw(q,t)for t in ages)
    assert ordered(q) and project(q)==q
    if whole:assert all(isinstance(w,int)for w in q.values())
    A=grid(pi,ages);B=grid(q,ages)
    assert all(B[k]<=A[k]for k in A)
    assert (A==B)==(pi==q)==ordered(pi)
    return int(A!=B)


def run():
    count=changed=0
    age=range(5)
    for x in choose(age,4):
        for y in product(age,repeat=4):
            changed+=check(Counter(zip(x,y)),True)
            count+=1
    rng=Random(901720)
    for _ in range(400):
        pi=Counter()
        for j in range(1+rng.randrange(12)):
            pi[rng.randint(-3,5),rng.randint(-3,5)]+=F(rng.randint(1,9),rng.randint(1,11))
        check(pi)
    # Sign classes may change. A pass that forbids this fails on disjoint gains.
    p=Counter({(0,1):1,(2,3):1})
    assert project(p)==Counter({(0,3):1,(2,1):1})
    # Being fixed is not equivalent to global undominance.
    diag=Counter({(0,0):1,(1,1):1,(2,2):1})
    cyc=Counter({(0,2):1,(1,0):1,(2,1):1})
    assert project(diag)==diag and project(cyc)==cyc
    before=grid(diag,[0,1,2]);after=grid(cyc,[0,1,2])
    assert before!=after and all(after[t]<=before[t]for t in before)
    empirical=0
    for x,y in data().values():
        for pi in (Counter(zip(x,y)),Counter(zip(x,reversed(y))),Counter(product(x,y))):
            check(pi);empirical+=1
    print('PASS',count,'ordered inputs,',changed,'strictly improved, 400 fractional tables,',
          empirical,'empirical plans, ties and fixed-point controls')


if __name__=='__main__':
    if not __debug__:raise SystemExit('Enable assertions')
    run()
