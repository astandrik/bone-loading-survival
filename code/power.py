"""Finite, exact upper bounds on power at a specified empirical alternative.

The null comparison laws are mathematical examples. Choosing them after observing
the data is permissible for a deterministic bound at the empirical law. It does
not turn that law into a validated model of future samples.
"""
from collections import Counter
from fractions import Fraction as Q
from math import comb
from cuts import data, W, table, ROOT
from prices import analytic


def feasible(x,y,wx,wy,h,H,r):
    """A single construction, enough to show the null is satisfied."""
    m=sum(t<=h for t in x)
    d=y.count(0)
    assert sorted(x)==x and sorted(y)==y
    assert min(wx+wy)>0 and sum(wx)==sum(wy)==1
    assert sum(wx[:m])<=sum(w for t,w in zip(y,wy)if t==H)
    early=sum(wy[:d])
    floor=sum(w*t for w,t in zip(wy,y))-sum(w*max(t,h) for w,t in zip(wx,x))
    D=sum(w*t for w,t in zip(wy,y))-sum(w*t for w,t in zip(wx,x))+h*early
    M=D-sum(w*(H-t) for w,t in zip(wx[:m],x[:m]))
    for w,t in zip(wx[m:],x[m:]):
        take=min(early,w)
        M+=take*(t-h)
        early-=take
    assert not early and D>=floor>0 and M-r*D<=0
    return D,M,floor


def envelope(p,q):
    """Probability vectors up to normalization, LR p/q in decreasing order."""
    P,Q0=sum(p),sum(q)
    assert len(p)==len(q) and all((a>0)==(b>0) for a,b in zip(p,q))
    i=j=0
    for k,(a,b) in enumerate(zip(p,q)):
        if 20*(j+b)>=Q0 and b:
            f=Q(Q0-20*j,20*b)
            assert 0<=f<=1 and 20*(j+f*b)==Q0
            power=(i+f*a)/P
            assert Q(1,20)<=power<=1
            return k,f,power
        i+=a;j+=b
    raise AssertionError('missing rejection boundary')


def one_arm(x,y,h,H,p):
    n=len(x)
    m=sum(t<=h for t in x)
    original=Q(m,n)
    assert p>original
    wx=[p/m]*m+[(1-p)/(n-m)]*(n-m)
    wy=[Q(1,n)]*n
    D,M,floor=feasible(x,y,wx,wy,h,H,Q(1,2))
    assert 2*M==D
    def probabilities(t):
        return [comb(n,i)*t.numerator**i*(t.denominator-t.numerator)**(n-i) for i in range(n+1)]
    k,f,power=envelope(probabilities(original),probabilities(p))
    return dict(p0=original,p_null=p,D=D,M=M,floor=floor,k=k,randomize=f,
                bound=power,upper_6=ceiling(power))


def tilt(a,b,scores):
    top=max(scores)
    w=[a**s*b**(top-s) for s in scores]
    full=sum(w)
    return [Q(z,full) for z in w]


def counts(sx,sy,n):
    """Ordinary polynomial convolution using exact integers."""
    c=[1]
    for scores in (sx,sy):
        items=list(Counter(scores).items())
        for _ in range(n):
            result=[0]*(len(c)+max(scores))
            for s,num in items:
                for i,v in enumerate(c):
                    result[i+s]+=v*num
            c=result
    assert sum(c)==n**(2*n)
    return c


def ceiling(x,digits=6):
    factor=10**digits
    y=-((-x.numerator*factor)//x.denominator)
    assert x<=Q(y,factor)<x+Q(1,factor)
    return f'{y//factor}.{y%factor:0{digits}d}'


def both_arms(x,y,h,H,r,t):
    v,P,B=analytic(x,y,h,H,r)
    sx=[int((2*z+5)//10) for z in B]
    sy=[int((2*(H-z)+5)//10) for z in P]
    a,b=t.numerator,t.denominator
    assert a>b
    n=len(x)
    wx=tilt(a,b,sx);wy=tilt(a,b,sy)
    D,M,floor=feasible(x,y,wx,wy,h,H,r)
    original=counts(sx,sy,n)
    # Relative to the empirical law the new likelihood is proportional
    # to t^s. Work with a common integer scale b^max_score.
    L=len(original)-1
    q=[];factor=b**L
    for i,c in enumerate(original):
        q.append(c*factor)
        if i!=L:
            assert factor%b==0
            factor=(factor//b)*a
    assert factor==a**L
    assert sum(q)==(sum(a**z*b**(max(sx)-z)for z in sx)*
                    sum(a**z*b**(max(sy)-z)for z in sy))**n
    k,f,power=envelope(original,q)
    assert power<Q(ceiling(power))
    return dict(r=r,v=v,t=t,margin=float(M-r*D),D=float(D),M=float(M),D_floor=float(floor),
                k=k,randomize=float(f),upper_6=ceiling(power))


def run(folder):
    # Explicit rational witnesses chosen via a one-dimensional pilot search.
    # No optimization or statistical fitting is needed to check their validity.
    factors={('F',730):{0:102767,Q(1,2):101186},
             ('F',720):{0:102280,Q(1,2):100215},
             ('M',730):{0:100717}, ('M',720):{0:100316}}
    first=[];second=[]
    for sex,(xx,yy)in data().items():
        for l,u in ((730,730),(720,744)):
            x=[W(t,l,900)for t in xx];y=[W(t,l,900)for t in yy]
            H=900-l;h=u-l
            if sex=='F':
                p={730:Q(4325,35202),720:Q(702,6515)}[l]
                first.append(dict(sex=sex,L=l,U=u,**one_arm(x,y,h,H,p)))
            for r,k in factors[sex,l].items():
                second.append(dict(sex=sex,L=l,U=u,**both_arms(x,y,h,H,r,Q(k,100000))))
    table(folder,'power_binomial',first)
    table(folder,'power',second)
    print('PASS',len(first),'binomial and',len(second),'two-arm likelihood-ratio upper bounds')


if __name__=='__main__':
    if not __debug__:raise SystemExit("Assertions required")
    run(ROOT/'results')
