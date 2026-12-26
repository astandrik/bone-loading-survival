"""Independent check of all null laws and power ceilings, using only the two CSVs and ages.

Construct a fractional coupling with integer capacities. Sum days directly. Compute
the power envelope from the positive part of a likelihood ratio, with score counts
recovered by differentiating a generating polynomial instead of repeated convolution.
"""
import csv
from math import lcm
from fractions import Fraction as F
from collections import Counter
from pathlib import Path

ROOT=Path(__file__).resolve().parents[1]


def read(name):
    with (ROOT/name).open() as f:
        return list(csv.DictReader(f))


def scaled(weights):
    d=lcm(*(x.denominator for x in weights))
    return [int(d*x)for x in weights]


def law(x,y,wx,wy,L,U,r,row):
    total=sum(wx)*sum(wy)
    a=[w*sum(wy)for w in wx];b=[w*sum(wx)for w in wy]
    assert sum(a)==sum(b)==total and min(a+b)>0
    # Allocate each early control to long DTAL support, then the remainder
    # in order, with a separate start for early DTAL partners.
    D=M=0
    for i,z in enumerate(x):
        order=range(59,-1,-1) if z<=U else range(60)
        for j in order:
            w=min(a[i],b[j])
            if w==0:continue
            t=y[j]
            if z<=U:
                assert t>=900
                start=max(L,z)
            else:
                start=U if t<=L else L
            assert L<=start<=U
            gap=w*(max(start,min(t,900))-max(start,min(z,900)))
            D+=gap
            if z>start and t>start:M+=gap
            a[i]-=w;b[j]-=w
            if not a[i]:break
    assert not any(a+b)
    assert M<=r*D and D>0
    if 't' in row:
        assert abs(F(M,total)-F(row['M']))<F(1,10**12)
        assert abs(F(D,total)-F(row['D']))<F(1,10**12)
    else:
        assert 2*M==D and F(D,total)==F(row['D'])
    # Check a uniform positive denominator independently over all starts.
    floor=sum(max(0,min(900,t)-U)*w for t,w in zip(y,wy))*sum(wx)
    floor-=sum(max(0,min(900,t)-L)*w for t,w in zip(x,wx))*sum(wy)
    if floor<=0:
        # Only the one-sided loss can depend on the start.
        floor=sum((max(L,min(900,t))-L)*w for t,w in zip(y,wy))*sum(wx)
        floor-=sum((max(U,min(900,t))-L)*w for t,w in zip(x,wx))*sum(wy)
    assert floor>0


def coefficients(sx,sy):
    base=Counter(i+j for i in sx for j in sy)
    lo=min(base);g=[base[i] for i in range(lo,max(base)+1)]
    # G F' = 60 G' F for F=G^60.
    u=[g[0]**60]
    for k in range(1,60*(len(g)-1)+1):
        a=sum((61*j-k)*g[j]*u[k-j] for j in range(1,min(k+1,len(g))))
        v,d=divmod(a,k*g[0])
        assert not d and v>=0
        u.append(v)
    assert sum(u)==3600**60
    return u,lo*60


def check_upper(sx,sy,t,row):
    p,start=coefficients(sx,sy)
    # Under the alternative, the counts are p. Under the null, tilt each
    # outcome proportional to t^s. Here t>1 so small scores favor P.
    a,b=t.numerator,t.denominator
    assert a>b
    C=int(row['k'])-start
    assert 0<=C<len(p) and p[C]>0
    # Integrate the positive part with a fixed multiplier at the cut,
    # avoiding division into very small probabilities.
    pivot=a**C*b**(len(p)-1-C)
    total=prior=positive=0
    for i in reversed(range(len(p))):
        z=a**i*b**(len(p)-1-i)
        total+=p[i]*z
        if z<pivot:prior+=p[i]*z
        positive+=p[i]*max(0,pivot-z)
    assert prior*20<=total<=(prior+p[C]*pivot)*20
    u=F(total+20*positive,20*pivot*sum(p))
    if 'bound'in row:assert u==F(row['bound'])
    assert 0<=F(row['upper_6'])-u<F(1,10**6)
    return float(u)


def check():
    data=read('inputs/ages.csv')
    def ages(k):return sorted(int(r['day'])for r in data if r['group']==k for j in range(int(r['frequency'])))
    cases=read('results/power.csv')+read('results/power_binomial.csv')
    assert len(cases)==8
    for row in cases:
        s='A'+row['sex'];L=int(row['L']);U=int(row['U'])
        x,y=ages(s),ages(s+'D')
        if 't'in row:
            r=F(row['r']);t=F(row['t']);v=F(row['v']);H=900-L
            def sx_value(z):
                w=max(0,min(900,z)-L)
                if z<=U:return H-r*w
                return max(w-r*w,v-r*(min(900,z)-U))
            def sy_value(z):
                if z<=L:return H-v
                return H-(1-r)*(min(900,z)-L)
            sx=[int(sx_value(i)/5+F(1,2))for i in x]
            sy=[int(sy_value(i)/5+F(1,2))for i in y]
        else:
            r=F(1,2);p=F(row['p_null']);q=F(row['p0'])
            sx=[int(i<=U) for i in x];sy=[0]*60
            assert sum(sx)==q*60
            t=p*(1-q)/(q*(1-p))
        wx=scaled([t**i for i in sx]);wy=scaled([t**i for i in sy])
        law(x,y,wx,wy,L,U,r,row)
        print('PASS',s,L,r,'power upper bound',round(check_upper(sx,sy,t,row),9))
    print('PASS eight fractional null couplings, direct days and exact power bounds')


if __name__=='__main__':
    if not __debug__:raise SystemExit('Assertions required')
    check()
