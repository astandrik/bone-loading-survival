"""Simultaneous improvement for every fixed landmark and nondecreasing score.

The keys are ordered pairs of ages and the values are nonnegative masses. No
normalization is needed. The procedure uses only marginal ranks after each
split, including in the presence of atoms or unequal weights.
"""
from collections import Counter
from fractions import Fraction as Q
from cuts import ROOT,data,table


def marginals(pi):
    left=Counter();right=Counter()
    for (x,y),w in pi.items():
        if w<0:raise ValueError('Negative mass')
        if w:
            left[x]+=w;right[y]+=w
    return left,right


def ordered(pi,reverse):
    """The two quantile couplings. Use exact integer or rational masses."""
    a,b=marginals(pi)
    i=j=0
    xs=sorted(a);ys=sorted(b,reverse=reverse)
    joint=Counter()
    while i<len(xs):
        x,y=xs[i],ys[j]
        w=min(a[x],b[y])
        joint[x,y]+=w
        a[x]-=w;b[y]-=w
        if not a[x]:i+=1
        if not b[y]:j+=1
    assert i==len(xs)and j==len(ys)
    return joint


def project(pi):
    pos=Counter({(x,y):w for (x,y),w in pi.items()if y>x and w})
    rest=Counter({(x,y):w for (x,y),w in pi.items()if y<=x and w})
    # Crossing to the other side of the diagonal is permitted in this pass.
    mixed=ordered(pos,True)
    result=Counter()
    for (x,y),w in mixed.items():
        if y>x:result[x,y]+=w
        else:rest[x,y]+=w
    ascending=ordered(rest,False)
    assert all(y<=x for x,y in ascending)
    result.update(ascending)
    assert marginals(result)==marginals(pi)
    return result


def gain(pi,a,b):
    return sum(w*(min(b,y)-min(b,x))for (x,y),w in pi.items()if x>a and y>a)


def run(folder):
    overview=[]
    for s,(x,y)in data().items():
        for rule in ('same_rank','opposite_rank','product'):
            if rule=='product':
                start=Counter((i,j)for i in x for j in y)
            else:
                start=Counter(zip(x,y if rule=='same_rank'else reversed(y)))
            p=project(start)
            assert project(p)==p
            count=sum(start.values())
            def g(v):return Q(gain(v,730,900),count)
            assert g(start)>=g(p)
            overview.append(dict(sex=s,initial=rule,edges=len(start),after_edges=len(p),
                             initial_M=g(start),after_M=g(p),gain=g(start)-g(p)))
    table(folder,'order_examples',overview)
    print('PASS two quantile rearrangements on weighted and whole-slot empirical examples')


if __name__=='__main__':
    if not __debug__:raise SystemExit('Assertions required')
    run(ROOT/'results')
