"""Finite-sample diagnostics. All model conditions are external to the table."""
from fractions import Fraction as Q
from math import comb,prod
from cuts import ROOT, W, data, table


def tail(n,k):
    return Q(sum(comb(n,j)for j in range(k,n+1)),2**n)


def upper_by_binomial(n,x):
    """Best upper bound from a positive part of a fair Bin(2n,1/2)."""
    best=Q(1)
    for h in range(0,2*n):
        if h>=x:break
        val=Q(sum((j-h)*comb(2*n,j)for j in range(h+1,2*n+1)),2**(2*n))/(x-h)
        best=min(val,best)
    return best


def day_permutation(x,y):
    """Exact subset count by packing polynomial coefficients in a large integer."""
    assert len(x)==len(y)
    n=len(x);S=sum(x)
    bits=2*n+1
    assert max(x+y)<100000 and min(x+y)>=0
    mask=(1<<(bits*(S+1)))-1
    counts=[1]+[0]*n
    for i,w in enumerate(x+y):
        for k in range(min(i+1,n),0,-1):
            counts[k]=(counts[k]+(counts[k-1]<<(w*bits)))&mask
    # Each coefficient is smaller than 2^(2n). Modular folding gives their
    # sum exactly since even the sum cannot reach 2^bits-1.
    numerator=counts[n]%((1<<bits)-1)
    return Q(numerator,comb(2*n,n))


def endpoint(x,y,a,b):
    n=len(x)
    p=sum(a<t<=b for t in x)
    q=sum(t<=b for t in y)
    fisher=Q(sum(comb(p+q,j)*comb(2*n-p-q,n-j)
                 for j in range(p,min(n,p+q)+1)),comb(2*n,n))
    def scan(t):
        return sum(a<i<=t for i in x)-sum(i<=t for i in y)
    largest=max(map(scan,x+y))
    when=min(i for i in x+y if scan(i)==largest)
    ks=Q(comb(2*n,n+largest),comb(2*n,n)) if largest>0 else Q(1)
    # The reflection principle counts paths meeting a one-sided barrier.
    return p,q,fisher,tail(2*n,n+p-q) if p>q else Q(1),largest,when,ks


def scores(x,y,l,u,b,r,eta=Q(1,4)):
    # Scale by the full length b-l. eta represents a fraction of this scale.
    H=b-l;h=u-l
    assert 0<=eta<=1-r*Q(h,H)
    t=H*eta
    X=[W(k,l,b)for k in x];Y=[W(k,l,b)for k in y]
    L=[((1-r)*Q(v,H) if v else eta)for v in Y]
    U=[(1-r*Q(v,H) if v<=h else max((1-r)*Q(v,H),eta-r*Q(v-h,H)))for v in X]
    assert min(L+U)>=0 and max(L+U)<=1
    return L,U


def evalue(L,U,r,lam=Q(3,4)):
    c=Q(3,4)*(1-r)
    return prod(1+lam*(a-c)for a in L)*prod(1+lam*(c-b)for b in U)


def run(folder):
    fixed=[];bet=[];uniform=[]
    for s,(x,y)in data().items():
        xw=[W(t,730,900)for t in x]
        yw=[W(t,730,900)for t in y]
        p,q,f,t,j,b,ks=endpoint(x,y,730,900)
        pp=day_permutation(xw,yw)
        fixed.append(dict(sex=s,total_gap=sum(yw)-sum(xw),exact_days=pp,
                          day_p=float(pp),in_window_x=p,through_end_y=q,
                          fisher_p=float(f),binomial_p=float(t),sup_count=j,
                          sup_age=b,one_sided_sup_bound=float(ks)))
        for r in (0,Q(1,2)):
            for l,u in [(730,730),(720,744)]:
                for eta in (Q(),Q(1,4)):
                    A,B=scores(x,y,l,u,900,r,eta)
                    e=evalue(A,B,r)
                    v=sum(A)-sum(B)
                    bound=upper_by_binomial(60,60+v)
                    bet.append(dict(sex=s,left=l,right=u,stop=900,r=r,eta=eta,
                            lower_sum=(900-l)*v,e_product=float(e),
                            iid_p_bound=min(1,1/float(e)),
                            paired_blocks_p_bound=min(1,float(e)**(-.5)),
                            size4_p_bound=min(1,float(e)**(-.25)),
                            convex_p_bound=float(bound)))
                    if eta:print(s,l,u,r,'product',float(e),'positive part',float(bound))
            # A minimum tests the intersection of the positive assertions.
            # A maximum needs a search correction for a claim about any window.
            for typ in ('common','by_pair'):
                E=[]
                for l,u in ([(k,k)for k in range(720,745)] if typ=='common' else [(720,744)]):
                    for b in range(890,915):
                        A,B=scores(x,y,l,u,b,r)
                        E.append((evalue(A,B,r),l,b))
                lo=min(E);hi=max(E)
                uniform.append(dict(sex=s,r=r,model=typ,windows=len(E),
                          min_e=float(lo[0]),start_min=lo[1],stop_min=lo[2],
                          max_e=float(hi[0]),start_max=hi[1],stop_max=hi[2],
                          require_every_window=min(1,1/float(lo[0])),
                          select_best_bonferroni=min(1,len(E)/float(hi[0]))))
        print(s,float(pp),'D p-value, endpoint Fisher',float(f),'scan',float(ks))
    table(folder,'fixed_tests',fixed)
    table(folder,'evidence',bet)
    table(folder,'across_windows',uniform)


if __name__=='__main__':
    if not __debug__:raise SystemExit("Assertions required")
    run(ROOT/'results')
