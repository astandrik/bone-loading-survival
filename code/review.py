"""Explicit sensitivity analyses added in manuscript review."""
from fractions import Fraction as Q
from itertools import product
from cuts import data,W,ROOT,table
from routes import solve
from power import tilt
from prices import analytic


def unilateral(folder):
    out=[]
    for sex,(x,y)in data().items():
        for l,u in [(730,730),(720,744)]:
            for lo,hi in [(0,0),(-1,1),(0,1),(-1,0),(0,2),(-2,0),(-2,2),(0,3),(-3,0)]:
                def boxes(z):return [(W(i+lo,l,900),W(i+hi,l,900))for i in z]
                floor=sum(W(t+lo,l,900)for t in y)-sum(max(u-l,W(t+hi,l,900))for t in x)
                assert floor>0
                c,p,price,m,d=solve(boxes(x),boxes(y),u-l,900-l,Q(1,2))
                assert d>=floor
                out.append(dict(sex=sex,start=l,latest=u,end=900,lo=lo,hi=hi,
                                margin=2*c,M=m,D=d,D_floor=floor))
    table(folder,'asymmetric',out)


def tilted_minimum(x,y,l,u,r,t):
    x=[W(i,l,900) for i in x];y=[W(i,l,900) for i in y]
    H=900-l;h=u-l
    v,P,B=analytic(x,y,h,H,r)
    sx=[int((2*z+5)//10)for z in B]
    sy=[int((2*(H-z)+5)//10)for z in P]
    wx=tilt(t.numerator,t.denominator,sx);wy=tilt(t.numerator,t.denominator,sy)
    early=sum(q for q,z in zip(wy,y)if not z)
    assert sum(q for q,z in zip(wx,x)if z<=h)<=sum(q for q,z in zip(wy,y)if z==H)
    # The first control above h at which the required zero DTAL mass
    # has been absorbed fixes an equality price at the changed law.
    resid=early
    for q,z in zip(wx,x):
        if z<=h:continue
        resid-=q
        if resid<=0:
            w=z-r*h
            break
    else:raise AssertionError('Missing threshold')
    assert 0<=w<=H-r*h
    value=sum(q*((1-r)*z if z else w)for q,z in zip(wy,y))
    value-=sum(q*(H-r*z if z<=h else max((1-r)*z,w-r*(z-h)))for q,z in zip(wx,x))
    # Direct primal with an atom split exactly at the changed threshold.
    den=sum(q*z for q,z in zip(wy,y))-sum(q*z for q,z in zip(wx,x))+early*h
    joint=den-sum(q*(H-z)for q,z in zip(wx,x)if z<=h)
    for q,z in zip(wx,x):
        if z<=h:continue
        d=min(early,q)
        joint+=d*(z-h);early-=d
    assert early==0 and value==joint-r*den
    return w,value


def controls(folder):
    import csv
    out=[]
    with (folder/'power.csv').open()as f:
        for row in csv.DictReader(f):
            s,l,u,r,t=row['sex'],int(row['L']),int(row['U']),Q(row['r']),Q(row['t'])
            x,y=data()[s]
            for step in [0,-1]:
                factor=t+Q(step,100000)
                w,val=tilted_minimum(x,y,l,u,r,factor)
                assert (val<0 if step==0 else val>0)
                out.append(dict(sex=s,start=l,latest=u,r=r,factor=factor,
                             delta_ticks=step,equality_price=w,margin=float(val),null=int(val<=0)))
    assert len(out)==12
    table(folder,'power_controls',out)


if __name__=='__main__':
    if not __debug__:raise SystemExit('Assertions required')
    unilateral(ROOT/'results')
    controls(ROOT/'results')
    print('PASS one-sided timing and exact reversed-sign controls for six tilted nulls')
