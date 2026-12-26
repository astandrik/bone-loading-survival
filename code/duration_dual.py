"""Dual bounds for a fixed duration, with a testable replacement for late supply.

For real shifts, row and column prices are computed with exact algebra on
the knots. No discretization of the allowed observation shifts is used.
"""
from bisect import bisect_right
from fractions import Fraction as Q
from collections import Counter
from itertools import accumulate
from cuts import data,table,W,ROOT
from split import residual


def level_prices(T,A,B,h,guard):
    """A measurable set is stored as a list of disjoint half-open intervals."""
    save,k,_,_,_=residual(T,A,B)
    assert 0<=guard<=h and (not T or min(T)>=guard)
    ks=sorted(set([0,h,guard]+T+A))
    u=Counter(T);v=Counter(A);D=len(T)-len(A)
    forced=[];free=[];length=0
    for lo,hi in zip(ks,ks[1:]):
        D+=v[lo]-u[lo]
        if lo<guard:assert D>=len(B)
        if D>k or lo<guard:
            forced.append((lo,hi));length+=hi-lo
        elif D==k:free.append((lo,hi))
    b=sorted(B)
    tau=max(length,b[k-1]if k else 0)
    assert tau<=(b[k]if k<len(b)else h)
    need=tau-length
    for lo,hi in free:
        if not need:break
        add=min(need,hi-lo)
        forced.append((lo,lo+add))
        need-=add
    assert not need
    forced.sort()
    start=[lo for lo,hi in forced]
    end=[hi for lo,hi in forced]
    prefix=[0]+list(accumulate(hi-lo for lo,hi in forced))
    def price(t):
        j=bisect_right(end,t)
        return prefix[j]+(max(0,t-start[j]) if j<len(start)else 0)
    assert price(h)==tau and price(guard)==guard
    dual=sum(t-price(t)for t in T)+sum(price(t)for t in A)+sum(max(tau-y,0)for y in B)
    assert dual==save
    return price,tau,save,k


def certify(x,y,h,w,mode):
    """Return None if the sufficient condition fails. Otherwise give two
    lower/upper estimates and a plan with the same limiting values.
    """
    assert sorted(x)==list(x) and sorted(y)==list(y) and len(x)==len(y)>0
    assert 0<=h<=w and w>0 and min(x[0],y[0])>=0 and max(x[-1],y[-1])<=w+h
    assert mode in ('real','integer','endpoints')
    if mode=='integer':assert all(int(t)==t for t in [*x,*y,h,w])
    m=sum(t<=h for t in x);d=y.count(0);n=len(x)
    if m+d>n:return None
    def possible(t):return (h if t>0 else 0)if mode=='endpoints'else t
    def J(t):
        if mode=='endpoints':return h if t>h else 0
        return min(h,t-int(mode=='integer'))
    excess=lambda z:max(0,z-w)
    cutoff=x[m+d-1]if d else h
    c=min(cutoff,w);guard=excess(cutoff);eta=cutoff-h
    small=[j for j in range(d,n-m)if y[j]<=w][::-1]
    big=[j for j in range(d,n-m)if y[j]>w]
    top=[excess(t)for t in x[m+d:]]
    price,tau,saving,k=level_prices(top,[J(y[j])for j in small],
                  [excess(y[j])for j in big],h,guard)
    if any(y[n-m+i]<w+max(possible(x[i]),tau)for i in range(m)):
        return None

    # Prices for M and E=D-M. An equality after summing certifies the plan.
    def control(t):
        if t<=h:return w
        v=excess(t)
        return max(c,min(t,w))+v-price(v)
    def treated(t):
        if t==0:return c
        if t<=w:return t-price(J(t))
        return w-max(0,tau-excess(t))
    mx=[control(t)for t in x];my=[treated(t)for t in y]
    ex=[w if t<=h else max(eta-(t-h),0)for t in x]
    ey=[-eta if t==0 else 0 for t in y]
    M=sum(my)-sum(mx);E=sum(ex)+sum(ey)
    assert M==sum(min(t,w)for t in y[d:n-m])-sum(min(t,w)for t in x[m+d:])-saving
    assert E==m*w-sum(t-h for t in x[m:m+d])
    slots=[(i,n-m+i,possible(x[i]),False)for i in range(m)]
    slots.extend((m+j,j,h,False)for j in range(d))
    for i,j in zip(reversed(range(m+d,n)),big[:k]+small+big[k:]):
        if y[j]>w:
            s=h if x[i]>y[j] else 0
        else:
            s=min(J(y[j]),excess(x[i]))
            if mode=='endpoints' and s:s=h
        slots.append((i,j,s,s==y[j]))
    assert sorted(i for i,j,s,l in slots)==sorted(j for i,j,s,l in slots)==list(range(n))
    for i,j,s,left in slots:
        assert 0<=s<=h and (not left or (mode=='real' and s>0))
        dt=W(y[j],s,s+w)-W(x[i],s,s+w)
        mt=dt if min(x[i],y[j])>s or (left and min(x[i],y[j])==s)else 0
        assert (mt,dt-mt)==(my[j]-mx[i],ex[i]+ey[j])
    return dict(m=m,d=d,tau=tau,k=k,guard=guard,c=c,eta=eta,M=M,D=M+E,
                mx=mx,my=my,ex=ex,ey=ey,slots=slots)


def run(folder):
    prices=[];overview=[]
    for sex,(xx,yy)in data().items():
        for kind in ('integer','real','endpoints'):
            x=[W(z,720,914)for z in xx];y=[W(z,720,914)for z in yy]
            q=certify(x,y,24,170,kind)
            head={k:v for k,v in q.items()if not isinstance(v,list)}
            overview.append(dict(sex=sex,mode=kind,**head))
            for i in range(len(x)):
                prices.append(dict(sex=sex,mode=kind,slot=i+1,x=x[i],y=y[i],
                  control_M=q['mx'][i],treated_M=q['my'][i],control_E=q['ex'][i],treated_E=q['ey'][i]))
    table(folder,'duration_dual',overview)
    table(folder,'duration_prices',prices)
    print('PASS six fixed-duration certificates')


if __name__=='__main__':
    if not __debug__:raise SystemExit('Assertions required')
    run(ROOT/'results')
