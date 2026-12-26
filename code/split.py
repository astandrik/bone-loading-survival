"""A rank formula for the fixed-duration residual assignment.

Right columns can either charge a fixed threshold against one unit of slope,
or pay a constant zero. A single sweep finds every useful threshold. Integer,
rational and exact real-input calculations are distinguished at the API.
Here numerical tests use only integers or rational numbers.
"""
from collections import Counter
from cuts import ROOT,data,table,W


def residual(T,A,B):
    """Return the optimal saving, an optimal active count and its proof data.

    T, A, B are unsorted nonnegative levels. len(T) = len(A)+len(B).
    """
    if len(T)!=len(A)+len(B) or min([0,*T,*A,*B])<0:
        raise ValueError('nonnegative levels and equal total counts required')
    tc,ac=Counter(T),Counter(A)
    u,v=len(T),len(A)
    above=[0]*(len(B)+1)
    last=basic=0
    for t in sorted({*tc,*ac}):
        basic+=min(u,v)*(t-last)
        above[min(len(B),max(u-v,0))]+=t-last
        u-=tc[t];v-=ac[t];last=t
    for i in range(len(B)-1,0,-1):
        above[i]+=above[i+1]
    gains=[k-b for k,b in zip(above[1:],sorted(B))]
    assert all(a>=b for a,b in zip(gains,gains[1:]))
    q=sum(g>0 for g in gains)
    val=basic+sum(gains[:q])
    top=sorted(T,reverse=True)
    # Evaluate the actual, unrelaxed rewards at the constructed optimizer.
    actual=sum(max(0,t-b)for t,b in zip(top[:q],sorted(B)[:q]))
    actual+=sum(min(t,a)for t,a in zip(top[q:],sorted(A,reverse=True)))
    actual+=sum(max(0,t-b) for t,b in zip(top[q+len(A):],sorted(B)[q:]))
    assert actual==val
    return val,q,basic,above[1:],gains


def solve(x,y,h,w,kind):
    """Inputs are sorted, clipped ages after the earliest start."""
    if not (0<=h<=w and w>0 and len(x)==len(y) and sorted(x)==list(x)
          and sorted(y)==list(y) and min([0,*x,*y])>=0 and max([0,*x,*y])<=h+w):
        raise ValueError('check the clipped inputs')
    n=len(x);m=sum(z<=h for z in x);d=y.count(0)
    if y.count(h+w)<m:raise ValueError('late count condition is required')
    if kind=='integer' and any(t!=int(t) for t in [h,w,*x,*y]):
        raise ValueError('whole-day model requires integer ages and widths')
    if kind not in ('integer','real','endpoints'):raise ValueError('unknown start model')
    c=list(reversed(range(m+d,n)))
    a=[j for j in range(d,n-m)if y[j]<=w][::-1]
    b=[j for j in range(d,n-m)if y[j]>w]
    def reach(t):
        if kind=='endpoints':return h if t>h else 0
        return min(t-int(kind=='integer'),h)
    def tail(z):return max(z-w,0)
    saving,k,base,L,gains=residual([tail(x[i]) for i in c],
                                  [reach(y[j]) for j in a],[tail(y[j])for j in b])
    U=sum(min(t,w) for t in y[d:n-m])-sum(min(t,w)for t in x[m+d:])
    E=m*w-sum(t-h for t in x[m:m+d])
    M=U-saving
    plan=[(i,n-1-i,h,False) for i in range(m)]
    plan.extend((m+j,j,h,False)for j in range(d))
    for i,j in zip(c,b[:k]+a+b[k:]):
        if y[j]>w:
            s=h if tail(x[i])>tail(y[j]) else 0
        else:
            s=min(tail(x[i]),reach(y[j]))
            if kind=='endpoints' and s>0:s=h
        plan.append((i,j,s,s==y[j]))
    assert sorted(i for i,_,_,_ in plan)==sorted(j for _,j,_,_ in plan)==list(range(n))
    actual_m=actual_d=0
    for i,j,s,left in plan:
        assert 0<=s<=h and (not left or (kind=='real' and s>0))
        diff=W(y[j],s,s+w)-W(x[i],s,s+w)
        actual_d+=diff
        if min(x[i],y[j])>s or (left and min(x[i],y[j])==s):
            actual_m+=diff
    assert (M,E)==(actual_m,actual_d-actual_m)
    return M,M+E,dict(left=len(a),right=len(b),active=k,base=base,
                      active_gain=saving-base,saving=saving,limits=sum(v for *_,v in plan)),L,gains,plan


def run():
    overview=[];hist=[]
    for sex,(X,Y) in data().items():
        for kind in ('integer','real','endpoints'):
            x=[W(t,720,914) for t in X]
            y=[W(t,720,914) for t in Y]
            M,D,q,L,gains,plan=solve(x,y,24,170,kind)
            overview.append(dict(sex=sex,mode=kind,**q,M=M,D=D))
            for j,(level,change)in enumerate(zip(L,gains),1):
                hist.append(dict(sex=sex,mode=kind,j=j,K=level,b=level-change,increment=change))
    table(ROOT/'results','split',overview)
    table(ROOT/'results','split_increments',hist)
    print('PASS closed rank calculation and actual plans for all six settings')


if __name__=='__main__':
    if not __debug__:raise SystemExit('Enable assertions')
    run()
