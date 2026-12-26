"""Sensitivity to directional restrictions. No biological monotonicity is assumed."""
from fractions import Fraction as F
from cuts import ROOT,W,table,data
from collections import Counter


def complete(n,initial):
    rest_i=[i for i in range(n) if i not in initial]
    rest_j=[j for j in range(n) if j not in initial.values()]
    assert len(rest_i)==len(rest_j)
    perm=dict(initial)
    perm.update(zip(rest_i,rest_j))
    assert sorted(perm)==sorted(perm.values())==list(range(n))
    return [perm[i]for i in range(n)]


def fixed(x,y):
    """Window 730-900. Return all overlap slices and the directional optimum."""
    a,b=730,900
    A=[W(t,a,b)for t in x if t>a];B=[W(t,a,b)for t in y if t>a]
    n=len(x)
    assert len(x)==len(y)==60 and all(u<=v for u,v in zip(x,y))
    rows=[]
    for k in range(max(0,len(A)-len(B)),min(len(A),n-len(B))+1):
        q=len(A)-k
        result=sum(B[:q])-sum(A[len(A)-q:])
        rows.append(dict(only_control=k,joint_count=q,min_M=result))
    # Corollary 2.4 of Nutz and Wang. Strict events use the right-continuous CDF.
    cumulative=0;smallest=n
    for t in range(a,b):
        g=sum(s<=t for s in x)-sum(s<=t for s in y)
        smallest=min(smallest,g)
        cumulative+=g-smallest
    return rows,cumulative


def harm(x,y):
    """Construct endpoints of the critical segment, and certify both harm budgets."""
    plan_rows=[];sums=[]
    N=len(x)
    for k in (2,3):
        ini={i:i for i in range(6-k)}
        ini.update({6-k+i:29+i for i in range(3+k)})
        ini.update({9+i:6-k+i for i in range(k)})
        ini.update({28:6,29:7})
        p=complete(N,ini);M=D=harm_count=solo=0
        for i,j in enumerate(p):
            u,v=x[i],y[j];d=W(v,730,900)-W(u,730,900)
            m=d if min(u,v)>730 else 0
            solo+=int(u>730>=v)
            harm_count+=int(v<u)
            M+=m;D+=d
            plan_rows.append(dict(control_only_budget=k,slot=i+1,partner=j+1,
                                 control=u,loaded=v,joint_term=m,days=d))
        assert (M,D,harm_count,solo)==(1094-141*k,1614,k+2,k)
        sums.append(dict(control_only=k,earlier_loaded=harm_count,M=M,D=D,margin=2*M-D))
    # Bounds use the two short controls and the two loaded durations below 24.
    gap=sum(W(t,730,900)for t in y)-sum(W(t,730,900)for t in x)
    X=[t-730 for t in x if t>730];Y=[t-730 for t in y if t>730]
    assert X[:3]==[24,24,29]and Y[:3]==[17,19,38]
    adjustment=sum(max(29-z,0)for z in X)
    floor=gap-170*(len(Y)-len(X))-adjustment
    assert floor==1094
    q=F(floor-gap//2,141)
    assert (q/N,(q+2)/N)==(F(287,8460),F(569,8460))
    return plan_rows,sums


def negative(x,y):
    """Independent verification of the negative ratio witness proposed in review."""
    X=[W(z,720,914)for z in x];Y=[W(z,720,914)for z in y]
    p=complete(60,{**{i:27+i for i in range(9)},**{9+i:i for i in range(4)},
                   **{46+i:13+i for i in range(14)}})
    price=lambda v:1141*46 if v==0 else min(1310*min(v,170),1141*170+169*max(v-24,0))
    charge=lambda v:1141*170 if v<=24 else max(1310*v,169*v+1141*46)
    assert sum(map(price,Y))==sum(map(charge,X))==10560721
    for a in set(X):
        for b in set(Y):
            for s in range(25):
                d=W(b,s,s+170)-W(a,s,s+170)
                for left in ([False,True]if s else [False]):
                    m=d if min(a,b)>s or (left and min(a,b)==s)else 0
                    assert price(b)-charge(a)<=1141*m+169*d
    out=[]
    for i,j in enumerate(p):
        s=744 if i<9 or i>=46 else 720
        d=W(y[j],s,s+170)-W(x[i],s,s+170)
        m=d if min(x[i],y[j])>s else 0
        assert price(Y[j])-charge(X[i])==1141*m+169*d
        out.append(dict(slot=i+1,partner=j+1,control=x[i],loaded=y[j],start=s,
                        M=m,D=d,price=price(Y[j]),charge=charge(X[i])))
    assert (sum(r['M']for r in out),sum(r['D']for r in out))==(-169,1141)
    return out


def perturb(x,y):
    """Move 1/1200 from a late to an early age or in the reverse direction."""
    from cuts import frontier
    rows=[]
    for l,u in [(730,730),(720,744)]:
        X=[W(t,l,900)for t in x for _ in range(20)]
        Y=[W(t,l,900)for t in y for _ in range(20)]
        for r in [F(0),F(1,2)]:
            def value(sample):return frontier(X,sorted(sample),u-l,r)[0]
            high=900-l
            v0=value(Y)
            minus=value(Y[1:]+[high]);plus=value([0]+Y[:-1])
            a,b=v0-minus,plus-v0
            assert b-a==11
            rows.append(dict(start=l,latest=u,r=r,left_slope=a,right_slope=b))
    return rows


def run(folder):
    limits=[];detailed=[];groups=data()
    for sex,(x,y)in groups.items():
        slices,value=fixed(x,y)
        D=sum(W(z,730,900)for z in y)-sum(W(z,730,900)for z in x)
        limits.append(dict(sex=sex,D=D,unrestricted=min(row['min_M']for row in slices),
                      entry_monotone=slices[0]['min_M'],directional=value,
                      minimum_sorted_step=min(b-a for a,b in zip(x,y))))
        detailed.extend(dict(sex=sex,**row)for row in slices)
    p,sums=harm(*groups['M'])
    table(folder,'harm_plans',p)
    table(folder,'harm',sums)
    table(folder,'direction',limits)
    table(folder,'control_only',detailed)
    table(folder,'male_negative',negative(*groups['M']))
    table(folder,'slopes',perturb(*groups['F']))
    print('PASS restricted comparisons, harm certificate, negative fraction and two slope jumps')


if __name__=='__main__':
    if not __debug__:raise SystemExit('Assertions required')
    run(ROOT/'results')
