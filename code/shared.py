"""A shared assignment across several windows. Costs are unnormalized sums."""
from fractions import Fraction as Q
from cuts import data,ROOT,table,fixed,W


def direct(pairs,windows):
    return sum(w*(min(b,y)-min(b,x)) for a,b,w in windows
               for x,y in pairs if min(x,y)>a)


def ordered(x,y,windows):
    """Under cap supply, return one minimum for the weighted sum.

    Input rows may carry non-unit window weights. Individual slots have
    common mass. No lower bound on the number of interior controls is used.
    """
    n=len(x);assert n==len(y)
    x=sorted(x);y=sorted(y)
    A=max(s for s,b,w in windows)
    B=max(b for s,b,w in windows)
    assert all(w>0 and b>A for s,b,w in windows)
    m=sum(t<=A for t in x)
    d=sum(t<=A for t in y)
    assert m<=sum(t>=B for t in y)
    base=sum(w*(sum(W(t,s,b)for t in y)-sum(W(t,s,b)for t in x)
                -sum(t<=s for t in x)*(b-s))for s,b,w in windows)
    def adjusted(t,r):
        return sum(w*((min(t,b)-s if r<=s else 0)+(b-t if t<=s else 0))
                   for s,b,w in windows)
    # Select d different control records in increasing order for early Y.
    # At most the d smallest controls beyond A can be necessary.
    opt=[(0,())]+[None]*d
    for i,t in enumerate(x[:m+d]):
        for j in reversed(range(min(d,i+1))):
            c,indices=opt[j]
            val=c+adjusted(t,y[j])
            cand=(val,indices+(i,))
            if opt[j+1] is None or cand<opt[j+1]:
                opt[j+1]=cand
    price,selected=opt[-1]
    # If a selected pair has x<y, replace that control by an unused late
    # control. The actual cost can only decrease. This covers flat ties.
    slots=list(selected)
    for j,i in enumerate(slots):
        if x[i]<y[j]:
            slots[j]=next(k for k in range(m,m+d)if k not in slots)
    rest=[i for i in range(n)if i not in slots]
    maps=list(zip(slots,range(d)))+list(zip(rest,reversed(range(d,n))))
    assert sorted(i for i,j in maps)==sorted(j for i,j in maps)==list(range(n))
    pairs=[(x[i],y[j])for i,j in maps]
    assert direct(pairs,windows)==base+price
    return base+price,pairs,slots


def together(x,y,windows):
    """True in the strict interior setting iff a simultaneous minimizer exists."""
    A=max(a for a,b,w in windows)
    m=sum(k<=A for k in x);d=sum(k<=A for k in y)
    assert sum(k>=max(b for a,b,w in windows)for k in y)>=m
    assert sum(A<k<min(b for a,b,w in windows)for k in x)>=d
    return all(not any(k<=a for k in y) or not any(a<k<=A for k in x)
               for a,b,w in windows)


def run(folder):
    summary=[];attaining=[]
    for sex,(x,y) in data().items():
        for bspec,ends in [('single',[900]),('grid',list(range(890,915)))]:
            windows=[(s,b,1)for s in range(720,745)for b in ends]
            total,plan,positions=ordered(x,y,windows)
            all_lower=sum(fixed(x,y,s,b)['min_joint']for s,b,w in windows)
            den=sum(fixed(x,y,s,b)['gap']for s,b,w in windows)
            assert together(x,y,windows)==(total==all_lower)
            # Independent integer objective at each individual start.
            for a in range(720,745):
                subset=[(s,b,w)for s,b,w in windows if s==a]
                v,_,_=ordered(x,y,subset)
                assert v==sum(fixed(x,y,s,b)['min_joint']for s,b,w in subset)
            summary.append(dict(sex=sex,window=bspec,number=len(windows),
                       sum_of_minima=all_lower,minimum_of_sum=total,
                       premium=Q(total-all_lower,60*len(windows)),
                       separate_ratio=Q(all_lower,den),same_ratio=Q(total,den),
                       assigned_early=' '.join(str(x[i])for i in positions)))
            for j,(s,t)in enumerate(plan):
                attaining.append(dict(sex=sex,window=bspec,row=j+1,control=s,loaded=t))
            print(sex,bspec,all_lower,total,[x[i]for i in positions])
    table(folder,'shared',summary)
    table(folder,'shared_witness',attaining)


if __name__=='__main__':
    if not __debug__:raise SystemExit("Assertions required")
    run(ROOT/'results')
