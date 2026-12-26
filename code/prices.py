"""Two scalar prices giving lower certificates for the interval-landmark problem.

No search routine from the accompanying article is used to validate a price.
"""
from fractions import Fraction as Q
from cuts import W,data,table,ROOT


def price_x(x,h,r,t,v):
    return (1-r)*x+max(0, t-x if x<=h else 0, v-(x-r*min(x,h)))


def price_y(y,r,t,v):
    return (1-r)*y-max(0,y-t)+(v if y==0 else 0)


def cut_value(X,Y,H,h,r,t,v):
    return sum(price_y(y,r,t,v) for y in Y)-sum(price_x(x,h,r,t,v) for x in X)


def certify_prices(X,Y,h,H,r,z):
    """Endpoints of the two price intervals, with exceptional empty end blocks."""
    n=len(X)
    d=Y.count(0)
    m=min(sum(x<=h for x in X),n-d)
    assert 0<=z<=m and n==len(Y)
    j=z+d
    k=lambda x:x-r*min(x,h)
    v0=k(X[j-1]) if j else 0
    v1=k(X[j]) if j<n else k(H)
    p0=r*X[z-1] if z else 0
    p1=r*X[z] if z<n and X[z]<=h else H
    # t and v must obey p0 <= t-v <= p1 and the quantile constraints.
    bottom=Y[n-z-1] if z<n-d else 0
    top=Y[n-z] if z else H
    t=max(bottom,v0+p0)
    v=max(v0,t-p1)
    assert t<=min(top,v1+p1,H)
    assert v0<=v<=v1 and p0<=t-v<=p1
    return t,v


def analytic(X,Y,h,H,r):
    """Optimize at the cap, the simple certificate used in the main data."""
    early=sum(a<=h for a in X)
    d=Y.count(0)
    if sum(y==H for y in Y)<early:
        raise ValueError('Insufficient cap mass')
    v=X[early+d-1]-r*h if d else 0
    A=[price_y(y,r,H,v) for y in Y]
    B=[price_x(x,h,r,H,v) for x in X]
    assert min(A+B)>=0 and max(A+B)<=H
    return v,A,B


def exact_cost(x,y,h,r):
    """Minimize from the definition over all integer dates by checking the knots.

    On a segment between knots the expression is affine. Endpoints from below
    can be omitted only because the minimum in the paper is attained.
    """
    values=[]
    for s in {0,h,min(x,h),min(y,h)}:
        d=max(y-s,0)-max(x-s,0)
        values.append((int(min(x,y)>s)-r)*d)
    return min(values)


def prove_matrix(X,Y,h,r,t,v):
    a=[price_x(x,h,r,t,v)for x in X]
    b=[price_y(y,r,t,v)for y in Y]
    for x,e in zip(X,a):
        for y,f in zip(Y,b):
            assert f-e <= exact_cost(x,y,h,r)
    return sum(b)-sum(a)


def run(folder):
    from cuts import frontier,plan
    reports=[]; witnesses=[]
    for sex,(a,b)in data().items():
        for l,u in [(730,730),(720,744)]:
            for age in [890,891,892,900,914]:
                H=age-l;h=u-l
                X=[W(x,l,age)for x in a];Y=[W(y,l,age)for y in b]
                for r in [0,Q(1,2)]:
                    expected,z=frontier(X,Y,h,r)
                    t0,v0=certify_prices(X,Y,h,H,r,z)
                    assert cut_value(X,Y,H,h,r,t0,v0)==expected
                    v,A,B=analytic(X,Y,h,H,r)
                    value=prove_matrix(X,Y,h,r,H,v)
                    assert value==sum(A)-sum(B)==expected
                    reports.append(dict(sex=sex,L=l,U=u,end=age,r=r,z=z,
                        t_general=t0,v_general=v0,t=H,v=v,dual=value))
                # A common assignment for the entire cap range 890--914.
                d=Y.count(0)
                px=sum(k<=u for k in a)
                yp=list(reversed(b[-px:]))+b[:d]+b[d:-px]
                assert sorted(yp)==b
                M=D=0
                for i,(x,y) in enumerate(zip(a,yp)):
                    start=max(l,x) if i<px else u if i<px+d else l
                    assert l<=start<=u
                    g=W(y,start,age)-W(x,start,age)
                    m=g if min(x,y)>start else 0
                    M+=m;D+=g
                    if age==900:
                        witnesses.append(dict(sex=sex,L=l,U=u,position=i+1,control_day=x,loaded_day=y,
                              start=start,joint=int(x>start and y>start),gap=g,contribution=m))
                assert M==reports[-2]['dual'] and M-Q(D,2)==reports[-1]['dual']
                frac=Q(M,D)
                if 0<=frac<=1:
                    v,A,B=analytic(X,Y,h,H,frac)
                    assert sum(A)==sum(B)
    table(folder,'prices',reports)
    table(folder,'witnesses',witnesses)
    print('PASS',len(reports),'lower certificates by all slot inequalities and equal-cost plans')

if __name__=='__main__':
    if not __debug__: raise SystemExit("Use Python without -O")
    run(ROOT/'results')
