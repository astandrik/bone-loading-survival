"""Breakdown certificates, common-cut continuations and timing counterexamples."""
from cuts import ROOT, W, data, table, frontier, stress, fixed, expand
from prices import analytic
from fractions import Fraction as Q


def replacements(x,y,l,u,b,r):
    # For a single replacement, the dual score of one row changes. The old
    # prices remain valid for all other inputs, even outside cap abundance.
    X=[W(t,l,b) for t in x]; Y=[W(t,l,b) for t in y]
    h=u-l;H=b-l
    v,A,B=analytic(X,Y,h,H,r)
    initial=sum(A)-sum(B)
    assert v>=1-r
    loss=sorted([(val-(1-r),'Y',j) for j,val in enumerate(A)]+
                [(H-val,'X',j) for j,val in enumerate(B)],reverse=True)
    k=0; lower=initial
    while lower>0:
        lower-=loss[k][0];k+=1
    # At k-1, even fractional ages with a positive score arbitrarily close
    # to zero can be permitted by replacing the Y floor by zero.
    robust=initial-sum(sorted(A+[H-z for z in B],reverse=True)[:max(0,k-1)])
    if k: assert robust>0
    x1=x.copy();y1=y.copy();changed=[]
    for _,arm,j in loss[:k]:
        t=x1 if arm=='X' else y1
        new=l if arm=='X' else l+1
        changed.append(f'{arm}.{j+1}.{t[j]}.{new}')
        t[j]=new
    x1.sort();y1.sort()
    trial=stress(x1,y1,l,u,b)
    val=trial['lower_M'] if r==0 else Q(trial['margin'],2)
    assert lower<=val<=0
    floor=min(sum(Y)-sum(max(h,i)for i in X)-k*H,trial['min_D'])
    assert floor>0
    return dict(left=l,right=u,r=r,initial=initial,minimum_edits=k,
                guaranteed_at_one_less=robust if k else '',alternative=val,
                alternative_M=trial['lower_M'],alternative_D=trial['witness_D'],
                D_floor=floor,edits=' '.join(changed))


def no_ties(x,y,l,u,b):
    # Use a strictly later integer landmark for controls in [l,u).
    X=[w for w in x if w<=u]
    Y=sorted(y,reverse=True)
    d=sum(t<=l for t in y)
    k=len(X)
    assert all(t<u for t in X) and Y[k-1]>=b
    assigned=Y[:k]+sorted(y)[:d]+sorted(y)[d:len(y)-k]
    assert sorted(assigned)==y
    m=z=0
    for i,(s,t) in enumerate(zip(x,assigned)):
        a=max(l,s+1) if i<k else u if i<k+d else l
        assert l<=a<=u and a!=s and a!=t
        gz=W(t,a,b)-W(s,a,b)
        m+=gz if min(s,t)>a else 0;z+=gz
    return m,z


def run(folder):
    changes=[];drops=[];window=[];tie=[]
    for sex,(x,y) in data().items():
        for l,u in ((730,730),(720,744)):
            for r in [0,Q(1,2)]:
                changes.append(dict(sex=sex,**replacements(x,y,l,u,900,r)))
        for side,g in [('X',x),('Y',y)]:
            for j in range(len(g)):
                new=g[:j]+g[j+1:]
                a,c=expand(new,y) if side=='X' else expand(x,new)
                # The positive-overlap identity applies even for unequal n.
                d=sum(t<=730 for t in c)
                k=sum(t<=730 for t in a)
                assert sum(t>=900 for t in c)>=k and len(a)==len(c)==3540
                z=sum(W(t,730,900)for t in c)-sum(W(t,730,900)for t in a)
                lo=z-170*k+sum(W(t,730,900)for t in a[k:k+d])
                drops.append(dict(sex=sex,deleted=side,position=j+1,day=g[j],D=Q(z,len(a)),
                             M=Q(lo,len(a)),lower_ratio=Q(lo,z)))
        for b in [890,891,892,900,914]:
            m,d=no_ties(x,y,720,744,b)
            tie.append(dict(sex=sex,stop=b,M=m,D=d,margin=2*m-d))
        for a in range(720,745):
            for b in (890,914):
                for t in (False,True) if a!=720 else (False,):
                    val=fixed(x,y,a,b,t)
                    window.append(dict(sex=sex,start=a,end=b,side=val['side'],min_joint=val['min_joint'],
                             gap=val['gap'],simple=val['simple'],simple_ratio=Q(val['simple'],val['gap'])))
        vals=[v['lower_ratio']for v in drops if v['sex']==sex]
        print(sex,'drop ratios',min(vals),max(vals),'edits',[v['minimum_edits']for v in changes if v['sex']==sex])
    table(folder,'edits',changes)
    table(folder,'leave_one_out',drops)
    table(folder,'simple',window)
    table(folder,'no_ties',tie)
    print('PASS replacement lower witnesses and',len(drops),'single deletions')


if __name__=='__main__':
    if not __debug__:raise SystemExit('Assertions required')
    run(ROOT/'results')
