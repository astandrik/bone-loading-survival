"""Exact finite-support calculations. No empirical animal pairing is assumed."""
from collections import Counter
import csv
from fractions import Fraction as Q
from hashlib import sha256
from math import lcm
from pathlib import Path
from statistics import median

ROOT=Path(__file__).resolve().parents[1]
FINGERPRINT="bf14239554ee6fb941a01be28d005340b0594ffba25d1d2b73d737f4b9ffe750"


def data():
    file=ROOT/'inputs/ages.csv'
    if sha256(file.read_bytes()).hexdigest()!=FINGERPRINT:
        raise ValueError("Changed empirical input")
    groups={k:[] for k in ('AM','AMD','AF','AFD')}
    with file.open() as f:
        for row in csv.DictReader(f):
            groups[row['group']].extend([int(row['day'])]*int(row['frequency']))
    assert all(len(v)==60 and v==sorted(v) for v in groups.values())
    return {s:(groups['A'+s],groups['A'+s+'D']) for s in 'FM'}


def table(folder,name,rows):
    rows=list(rows)
    with (folder/(name+'.csv')).open('w',newline='') as f:
        w=csv.DictWriter(f,fieldnames=list(rows[0]),lineterminator='\n')
        w.writeheader()
        w.writerows(rows)


def expand(x,y):
    n=lcm(len(x),len(y))
    return sorted(list(x)*(n//len(x))),sorted(list(y)*(n//len(y)))


def W(t,a,b):
    return max(0,min(t,b)-a)


def fixed(x,y,a,b,left=False):
    """left=True denotes the limit just below a. A tie can then have a positive flag and zero score."""
    assert b>a
    n=len(x)
    assert n==len(y)
    X=[W(t,a,b)for t in x if t>a or (left and t==a)]
    Y=[W(t,a,b)for t in y if t>a or (left and t==a)]
    A,B=len(X),len(Y)
    first=max(0,A+B-n);last=min(A,B)
    # At a fixed overlap, select opposite tails. Scan every overlap.
    lower=upper=0
    vals=[]
    for k in range(last+1):
        if k:
            lower+=Y[k-1]-X[-k]
            upper+=Y[-k]-X[k-1]
        if k>=first:
            vals.append((lower,upper,k))
    lo,kmin=min((low,k)for low,up,k in vals)
    hi,kmax=max((up,k)for low,up,k in vals)
    delta=sum(Y)-sum(X)
    return dict(start=a,end=b,side='left'if left else 'at',n=n,early_x=n-A,early_y=n-B,
                overlap_min=first,overlap_max=last,gap=delta,min_joint=lo,max_joint=hi,
                lower_k=kmin,upper_k=kmax,simple=delta-(n-A)*(b-a),
                day_lower=Q(lo,n),day_upper=Q(hi,n),
                ratio=Q(lo,delta) if delta>0 else '',margin=2*lo-delta,
                conditional_lo=Q(vals[0][0],first) if first else '',
                conditional_hi=Q(vals[0][1],first) if first else '')


def cost(x,y,h,r):
    """Clipped x,y in [0,H]. Take the least joint minus r times the gap."""
    return (1-r)*(y-x)-(max(y-x,0) if x<=h else 0)+(x-r*min(x,h) if y==0 else 0)


def attaining(x,y,h):
    """Smallest-price date in one convenient selection among ties. Works for all r in [0,1]."""
    if x<y and x<=h:
        return x
    if y==0 and x>y:
        return h
    return 0


def pair_values(x,y,s):
    d=max(0,y-s)-max(0,x-s)
    return (d if min(x,y)>s else 0),d


def frontier(X,Y,h,r):
    """All sums are in units of one slot. X,Y sorted from least to greatest."""
    n=len(X)
    d=Y.count(0)
    m=min(sum(x<=h for x in X),n-d)
    assert n==len(Y) and 0<=r<=1
    val=(1-r)*(sum(Y)-sum(X))+sum(x-r*min(x,h)for x in X[:d])
    best=(val,0)
    slopes=[]
    for j in range(m):
        marginal=r*X[j]+X[j+d]-r*min(X[j+d],h)-Y[n-1-j]
        slopes.append(marginal)
        val+=marginal
        best=min(best,(val,j+1))
    assert slopes==sorted(slopes)
    return best


def plan(X,Y,h,z):
    d=Y.count(0)
    n=len(X)
    assert 0<=z<=min(n-d,sum(t<=h for t in X))
    # First z receive the last z, next d receive zero, others receive the middle.
    # For unselected residual low-low pairs the actual cost can only decrease.
    return list(zip(X, list(reversed(Y[n-z:])) + list(Y[:n-z]),strict=True))


def robust(x,y,left,right,b,r):
    """The lower date varies by pair in [left,right], upper age b does not."""
    assert left<=right<b and len(x)==len(y)
    x=[W(v,left,b) for v in x]
    y=[W(v,left,b) for v in y]
    h=right-left
    val,z=frontier(x,y,h,r)
    pairs=plan(x,y,h,z)
    A=D=0
    for u,v in pairs:
        s=attaining(u,v,h)
        a,d=pair_values(u,v,s)
        assert a-r*d==cost(u,v,h,r)
        A+=a;D+=d
    assert A-r*D==val
    return val,z,A,D


def d_extremes(X,Y,h):
    q=sum(Y)-sum(X)
    dif=[min(v,h)-min(u,h) for u,v in zip(X,reversed(Y),strict=True)]
    return q-sum(max(t,0) for t in dif),q+sum(max(-t,0)for t in dif)


def stress(x,y,l,u,b):
    n=len(x)
    X=[W(t,l,b)for t in x];Y=[W(t,l,b)for t in y]
    h=u-l
    dmin,dmax=d_extremes(X,Y,h)
    A,z,_,D=robust(x,y,l,u,b,0)
    margin,zh,_,_=robust(x,y,l,u,b,Q(1,2))
    r=''
    if 0<=A<=D and dmin>0:
        # When different optimizers matter, solve the finite fractional program.
        r=Q(A,D)
        for _ in range(n+2):
            gap,k,m,d=robust(x,y,l,u,b,r)
            assert d>0 and gap<=0
            if gap==0:
                break
            r=Q(m,d)
        else:raise ArithmeticError("Fractional search did not terminate")
    early=sum(t<=u for t in x);exits=sum(t<=l for t in y)
    late=sum(t>=b for t in y)
    if late>=early:
        raw=sum(Y)-sum(X)+exits*h
        cost0=sum(b-max(l,t)for t in x if t<=u)
        saved=sum(t-h for t in X[early:early+exits])
        assert raw-cost0+saved==A and 2*A-raw==2*margin
        if r!='':assert r==Q(A,raw)
    return dict(left=l,right=u,end=b,n=n,early_control=early,early_loaded=exits,
                cap_loaded=late,min_D=dmin,max_D=dmax,lower_M=A,witness_D=D,
                margin=2*margin,best_z=z,half_z=zh,lower_ratio=r)


def run(folder):
    cohorts=data()
    characteristics=[]; grid=[]; varying=[]; main=[]
    for sex,(x,y)in cohorts.items():
        characteristics.append(dict(sex=sex,nx=len(x),ny=len(y),mean_x=Q(sum(x),len(x)),
          mean_y=Q(sum(y),len(y)),difference=Q(sum(y)-sum(x),len(x)),
          median_x=median(x),median_y=median(y),minimum_x=x[0],minimum_y=y[0]))
        for a in range(720,745):
            for b in range(890,915):
                for side in ([False,True] if a!=720 else [False]):
                    item=fixed(x,y,a,b,side)
                    grid.append(dict(sex=sex,**item))
                    if not side:
                        A,z,_,D=robust(x,y,a,a,b,Q(1,2))
                        assert 2*A==item['margin'] and D==item['gap']
        for b in range(890,915):
            varying.append(dict(sex=sex,**stress(x,y,720,744,b)))
        for a,b in [(730,900),(730,1000),(730,1095),(900,1000)]:
            main.append(dict(sex=sex,**fixed(x,y,a,b)))
        print(sex,'grid',min(item['ratio']for item in grid if item['sex']==sex),
              max(item['ratio']for item in grid if item['sex']==sex))
        for b in (890,900,914):
            print(sex,'paired',b,next(v for v in varying if v['sex']==sex and v['end']==b))
    table(folder,'cohorts',characteristics)
    table(folder,'fixed',main)
    table(folder,'grid',grid)
    table(folder,'paired',varying)

if __name__=='__main__':
    if not __debug__: raise SystemExit('Assertions required')
    run(ROOT/'results')
