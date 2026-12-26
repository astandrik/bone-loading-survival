"""Exact integer transshipment for independent intervals and a pair-specific cut.

X and Y need equal group sizes for integral completions. All quantities are
stored as sums, multiplied by the denominator of r. No third-party solver.
"""
from collections import Counter
from fractions import Fraction as Q
from itertools import permutations
from cuts import W,ROOT,table,data


def options(x,y,H,h,r):
    """Intervals are clipped and shifted to [0,H]. Each option has cost and a witness."""
    assert 0<=r<=1 and 0<=h<H
    p=r.numerator
    a=r.denominator-p
    X=[];Y=[]
    for lo,hi in x:
        assert 0<=lo<=hi<=H
        row={0:(-a*hi,hi),2:(p*max(lo-h,0),lo)}
        if lo<=h:
            row[1]=(p*lo,lo)
        X.append(row)
    for lo,hi in y:
        assert 0<=lo<=hi<=H
        row={}
        if hi>0:
            row[0]=(a*max(lo,1),max(lo,1))
            row[1]=(-p*hi,hi)
        if lo==0:
            row[2]=(0,0)
        Y.append(row)
    return X,Y


def balance(X,Y):
    """Move one unit along a least-cost augmenting path between the three labels.

    Final optimality is checked separately by feasible node prices. No runtime
    claim about the choice of paths is needed for the numerical certificates.
    """
    assert len(X)==len(Y)
    rows=X+Y
    n=len(X)
    chosen=[min(t,key=t.get) for t in rows]
    V=range(3)
    for _ in range(n+1):
        diff=[0,0,0]
        delta={}
        for i,(row,k) in enumerate(zip(rows,chosen)):
            diff[k]+=1 if i<n else -1
            for j in row:
                if k==j:
                    continue
                uv=(k,j)if i<n else(j,k)
                option=(row[j][0]-row[k][0],i,j)
                if uv not in delta or option<delta[uv]:
                    delta[uv]=option
        if not any(diff):
            break
        paths=[]
        for s,e,t in permutations(V):
            if diff[s]<=0 or diff[t]>=0:
                continue
            for path in (((s,t),),((s,e),(e,t))):
                if all(a in delta for a in path):
                    paths.append((sum(delta[a][0] for a in path),path))
        _,path=min(paths)
        assert len({delta[a][1]for a in path})==len(path)
        for uv in path:
            _,i,new=delta[uv]
            chosen[i]=new
    else:
        raise ArithmeticError("Not balanced")
    assert Counter(chosen[:n])==Counter(chosen[n:])
    # Difference constraints at the optimum, with a zero-cost super-source.
    z=[0,0,0]
    for _ in range(2):
        for (u,v),(price,_,_) in delta.items():
            z[v]=min(z[v],z[u]+price)
    z=[p-z[0] for p in z]
    assert all(z[v]-z[u]<=price for (u,v),(price,_,_)in delta.items())
    dual=sum(min(t[0]-z[k]for k,t in row.items())for row in X)
    dual+=sum(min(t[0]+z[k] for k,t in row.items())for row in Y)
    total=sum(row[k][0] for row,k in zip(rows,chosen))
    assert total==dual
    return chosen[:n],chosen[n:],z,total


def solve(x,y,h,H,r):
    assert len(x)==len(y) and isinstance(r,(int,Q))
    X,Y=options(x,y,H,h,r)
    left,right,z,total=balance(X,Y)
    # Decompose the integral flow and check its cost using the original objective.
    pairs=[]
    for k in range(3):
        I=[i for i,m in enumerate(left) if m==k]
        J=[j for j,m in enumerate(right) if m==k]
        for i,j in zip(I,J,strict=True):
            t=X[i][k][1];w=Y[j][k][1]
            def score(s):
                d=max(0,w-s)-max(0,t-s)
                v=d if min(t,w)>s else 0
                return r.denominator*v-r.numerator*d,v,d,s
            value,m,d,a=min(score(s) for s in (0,h,min(t,h),min(w,h)))
            assert value==X[i][k][0]+Y[j][k][0]
            assert x[i][0]<=t<=x[i][1] and y[j][0]<=w<=y[j][1]
            pairs.append((i,j,k,t,w,a,m,d))
    assert sorted(p[0]for p in pairs)==sorted(p[1]for p in pairs)==list(range(len(x)))
    m=sum(row[6]for row in pairs);d=sum(row[7]for row in pairs)
    assert r.denominator*m-r.numerator*d==total
    return Q(total,r.denominator),pairs,z,m,d


def cases(x,y,l,u,b,delta):
    def age(t):return W(t,l,b)
    box=lambda group:[(age(t-delta),age(t+delta)) for t in group]
    return box(x),box(y),u-l,b-l


def D_lower(x,y,l,u,b,eps):
    # Uniform lower bound. It does not require a common extremizer.
    return sum(W(i-eps,l,b)for i in y)-sum(max(u-l,W(i+eps,l,b))for i in x)


def run(folder):
    thresholds=[];knots=[];proofs=[]
    for sex,(x,y)in data().items():
        for l,u in [(730,730),(720,744)]:
            for kind,r in [('positive',0),('majority',Q(1,2))]:
                first=None
                for eps in range(181):
                    value,pairs,z,m,d=solve(*cases(x,y,l,u,900,eps),r)
                    dl=D_lower(x,y,l,u,900,eps)
                    thresholds.append(dict(sex=sex,left=l,right=u,claim=kind,
                        delta=eps,r=r,lower=value,D_floor=dl,witness_M=m,
                        witness_D=d,price1=z[1],price2=z[2],scale=r.denominator))
                    if value<=0:
                        first=eps
                        break
                assert first is not None
                for eps in sorted({0,max(0,first-1),first}):
                    v,pairs,_,_,_=solve(*cases(x,y,l,u,900,eps),r)
                    for i,j,k,xx,yy,s,aa,dd in pairs:
                        tx=min(max(xx+l,x[i]-eps),x[i]+eps)
                        ty=min(max(yy+l,y[j]-eps),y[j]+eps)
                        assert (W(tx,l,900),W(ty,l,900))==(xx,yy)
                        proofs.append(dict(sex=sex,left=l,right=u,claim=kind,delta=eps,
                            slot_x=i+1,slot_y=j+1,mode=k,time_x=tx,time_y=ty,
                            start=l+s,contribution=aa,difference=dd))
                print('interval',sex,l,u,kind,first,'alternative M,D',m,d)
        for radius in range(91):
            l=730-radius;u=730+radius
            sign=solve(*cases(x,y,l,u,900,0),0)[0]
            half=2*solve(*cases(x,y,l,u,900,0),Q(1,2))[0]
            knots.append(dict(sex=sex,radius=radius,left=l,right=u,M=sign,
                              margin=half,D_floor=D_lower(x,y,l,u,900,0)))
    table(folder,'timing',thresholds)
    table(folder,'timing_witness',proofs)
    table(folder,'radius',knots)
    print('PASS',len(thresholds),'interval problems and',2*len(knots),'calendar problems, all primal-dual exact')


if __name__=='__main__':
    if not __debug__:raise SystemExit('Assertions required')
    run(ROOT/'results')
