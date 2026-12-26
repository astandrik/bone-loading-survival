"""Fixed follow-up duration after a movable start, and the female shift-budget example.

All dates, gains and slacks are exact integers. A real-date left limit is coded by
s=y and 'left'. Such a value is an infimum. It does not by itself give a feasible
pairing at the reported date.
"""
from fractions import Fraction as Q
from cuts import data, W, table, ROOT, fixed, stress


def merge_plan(x,y,h,w,kind):
    """Known ages clipped at w+h. Return a minimizer of M-rD for every r in [0,1]."""
    assert kind in ('real','integer','endpoints')
    assert sorted(x)==x and sorted(y)==y and len(x)==len(y)
    assert min(x+y)>=0 and max(x+y)<=w+h and 0<=h<=w and w>0
    n=len(x)
    m=sum(u<=h for u in x);d=y.count(0)
    if y.count(w+h)<m:raise ValueError('Insufficient late mass')
    # Pair all early controls with outcomes at the upper cap. Pair the d
    # earliest positive controls after h with zero outcomes.
    plan=[(i,n-1-i,h,False) for i in range(m)]
    plan.extend((m+j,j,h,False) for j in range(d))
    last=n-m
    split=next((j for j in range(d,last) if y[j]>w),last)
    left=list(reversed(range(d,split)))
    right=list(range(split,last))
    controls=list(reversed(range(m+d,n)))
    def cap(t):return max(0,t-w)
    def reach(j):
        if kind=='endpoints':return h if y[j]>h else 0
        return min(h,y[j]-int(kind=='integer'))
    # Two monotone lists of destinations for decreasing controls.
    v={(0,0):0}
    back={}
    for i in range(len(left)+1):
        for j in range(len(right)+1):
            if not i+j:continue
            c=controls[i+j-1]
            t=cap(x[c])
            opts=[]
            if i:
                z=left[i-1]
                opts.append((v[i-1,j]+min(t,reach(z)),i-1,j,z))
            if j:
                z=right[j-1]
                opts.append((v[i,j-1]+max(t-cap(y[z]),0),i,j-1,z))
            best,a,b,z=max(opts)
            v[i,j]=best
            back[i,j]=(a,b,c,z)
    i,j=len(left),len(right)
    gain=v[i,j]
    while i+j:
        i,j,c,z=back[i,j]
        if y[z]<=w:
            s=min(cap(x[c]),reach(z))
            if kind=='endpoints' and s>0:s=h
        else:
            s=h if cap(x[c])>cap(y[z])else 0
        plan.append((c,z,s,s==y[z]))
    assert sorted(i for i,j,s,l in plan)==sorted(j for i,j,s,l in plan)==list(range(n))
    assert all(0<=s<=h and (not l or (kind=='real' and s>0)) for i,j,s,l in plan)
    baseline=sum(min(z,w)for z in y[d:last])-sum(min(z,w)for z in x[m+d:])
    M=baseline-gain
    D=M+m*w-sum(t-h for t in x[m:m+d])
    attained=score(x,y,h,w,plan)
    assert attained==(M,D)
    return M,D,gain,sorted(plan)


def score(x,y,h,w,plan):
    D=M=0
    for i,j,s,left in plan:
        gap=W(y[j],s,s+w)-W(x[i],s,s+w)
        D+=gap
        if (min(x[i],y[j])>=s if left else min(x[i],y[j])>s):
            M+=gap
    return M,D


def budget(x,y):
    """A sharp threshold for deviations from day 720 in the female table."""
    assert x[:7]==[0,0,0,0,7,23,37] and y[0]==0
    n=len(x);h=24;w=170
    # The two lines correspond to feasible price/shift penalty pairs.
    for v,lam,constant in [(15,317,572),(37,273,528)]:
        def P(t):return min(t,w) if t else 2*v
        def Qx(t):
            if not t:return 2*w
            z=min(t,w)
            return max(z,2*v-z,2*w-lam if t<=h else 0)
        base=sum(map(P,y))-sum(map(Qx,x))
        assert base==constant
        # Verify actual ages and limits from the left at all integer knots.
        for a in set(x):
            for b in set(y):
                for s in range(h+1):
                    diff=W(b,s,s+w)-W(a,s,s+w)
                    lower=P(b)-Qx(a)-lam*(s>0)
                    assert (1 if min(a,b)>s else -1)*diff>=lower
                    if s:assert (1 if min(a,b)>=s else -1)*diff>=lower
    rows=[]
    for k in (0,1,2):
        late={0:[],1:[5],2:[4,5]}[k]
        early=list(range(4))+late
        used={c:n-1-i for i,c in enumerate(early)}
        unused=iter(range(n-len(early)))
        plan=[(i,used[i] if i in used else next(unused),h if i in late else 0,False)
              for i in range(n)]
        assert sorted(j for i,j,s,g in plan)==list(range(n))
        M,D=score(x,y,h,w,plan)
        val=2*M-D
        assert val==[572,255,-18][k]
        assert val==max(572-317*k,528-273*k)
        rows.append(dict(slots=k,M=M,D=D,margin=val,share=Q(M,D),
                         delayed_controls=' '.join(str(720+x[i])for i in late)))
    assert Q(528,273*n)==Q(44,1365)
    return rows


def run(folder):
    out=[];alloc=[];clocks=[];ranges=[]
    for sex,(a,b)in data().items():
        l,h,w=720,24,170
        x=[W(z,l,l+w+h)for z in a];y=[W(z,l,l+w+h)for z in b]
        lower=sum(max(0,z-h)for z in y)-sum(min(z,w)for z in x)
        assert lower>0
        if sex=='F':table(folder,'budget',budget(x,y))
        for kind in ('real','integer','endpoints'):
            M,D,gain,plan=merge_plan(x,y,h,w,kind)
            assert D>=lower
            out.append(dict(sex=sex,dates=kind,width=w,D_floor=lower,baseline=M+gain,
                            gain=gain,M=M,D=D,share_if_nonnegative=Q(M,D) if 0<=M<=D else '',
                            margin=2*M-D,left_limits=sum(v for i,j,s,v in plan)))
            for i,j,s,left in plan:
                alloc.append(dict(sex=sex,dates=kind,control_slot=i+1,loaded_slot=j+1,
                                  control=a[i],loaded=b[j],start=l+s,end=l+s+w,
                                  side='left' if left else 'at'))
        for start,stop in [(672,842),(672,900),(720,890),(730,900),(730,913),(731,913),(744,914)]:
            q=fixed(a,b,start,stop)
            clocks.append(dict(sex=sex,start=start,stop=stop,D=q['gap'],M=q['min_joint'],
                               ratio=q['ratio']))
        for L,U in [(672,720),(672,731),(672,744),(720,744),(730,731)]:
            q=stress(a,b,L,U,900)
            ranges.append(dict(sex=sex,L=L,U=U,stop=900,D_floor=q['min_D'],
                               D=q['witness_D'],M=q['lower_M'],ratio=q['lower_ratio']))
    table(folder,'width',out)
    table(folder,'width_plan',alloc)
    table(folder,'calendar',clocks)
    table(folder,'landmarks',ranges)
    print('PASS fixed-duration merge, explicit plans and movable-start threshold')


if __name__=='__main__':
    if not __debug__:raise SystemExit('Assertions required')
    run(ROOT/'results')
