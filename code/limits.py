"""Level-controlled testing when the population claim tolerates timing exceptions.

At each tolerance, mix a feasible zero-cost empirical plan and the fixed-start
tilted null plan at the level of the two arm marginals. The observed data model
is then the product of draws from those two mixture margins.
"""
from fractions import Fraction as Q
from math import isqrt
from cuts import ROOT, W, data,table
from prices import analytic
from power import tilt,feasible


def moment_interval(law,rho):
    n=len(law)
    modified=[rho/n+(1-rho)*a for a in law]
    assert sum(modified)==1 and min(modified)>0
    if rho==1:return Q(1),Q(1)
    # Enclose each term of sum P^2/Q by rationals to prevent enormous powers.
    scale=10**22
    units=[Q(1,n*n)/a*scale for a in modified]
    low=max(scale,sum(int(t) for t in units))
    high=sum(-(-t.numerator//t.denominator) for t in units)
    assert 0<=high-low<=n
    return Q(low,scale),Q(high,scale)


def round_up(moment):
    scale=10**6
    sq=Q(19,400)*(moment-1)*scale**2
    k=isqrt(sq.numerator//sq.denominator)
    if k*k<sq:k+=1
    assert (k-1)**2<sq<=k*k or k==sq==0
    return Q(1,20)+Q(k,scale)


def run(folder):
    results=[]
    for sex,(x,y)in data().items():
        n=len(x)
        r,t,crit=(Q(1,2),Q(101186,100000),Q(173,840))if sex=='F'else (0,Q(100717,100000),Q(17,60))
        X=[W(z,730,900)for z in x];Y=[W(z,730,900)for z in y]
        v,p,u=analytic(X,Y,0,170,r)
        wx=tilt(t.numerator,t.denominator,[int((2*z+5)//10)for z in u])
        wy=tilt(t.numerator,t.denominator,[int((2*(170-z)+5)//10)for z in p])
        D,M,unused=feasible(X,Y,wx,wy,0,170,r)
        assert M-r*D<0
        def floor(px,py):
            return sum(w*W(z,744,914) for w,z in zip(py,y))-sum(w*W(z,720,890) for w,z in zip(px,x))
        known=floor([Q(1,n)]*n,[Q(1,n)]*n)
        tilted=floor(wx,wy)
        assert min(known,tilted)>0
        for beta in [Q(j,100)for j in [0,5,10,15,20,25]if Q(j,100)<crit]+[crit]:
            rho=beta/crit
            assert rho*crit==beta and (1-rho)*(M-r*D)<=0
            A=moment_interval(wx,rho);B=moment_interval(wy,rho)
            bounds=[round_up((a*b)**n) for a,b in zip(A,B)]
            assert bounds[0]==bounds[1]
            value=bounds[1]
            results.append(dict(sex=sex,r=r,critical_share=crit,tolerance=beta,empirical_weight=rho,
                                D_floor=float(rho*known+(1-rho)*tilted),
                                second_moment_upper_6=f'{float(value):.6f}'))
    assert len(results)==13
    table(folder,'power_timing',results)
    print('PASS 13 timing-mixture power ceilings with rational enclosures')


if __name__=='__main__':
    if not __debug__:raise SystemExit('Assertions required')
    run(ROOT/'results')
