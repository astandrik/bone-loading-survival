"""Additional diagnostics, including the change of calendar and example reversals."""
from fractions import Fraction as Q
from itertools import permutations
from cuts import data,fixed,stress,table,ROOT,W
from routes import solve,cases


def run(folder):
    groups=data();results=[];loss=[];ties=[]
    for s,(x,y) in groups.items():
        for left,right in ((730,730),(720,744)):
            for b in [890,891,892,900,914]:
                r=stress(x,y,left,right,b)
                m=r['early_control'];d=r['early_loaded']
                spare=sum(min(t,b)-right for t in x[m:m+d])
                debit=sum(b-max(t,left) for t in x[:m])
                nominal=sum(W(v,left,b)for v in y)-sum(W(v,left,b)for v in x)
                den=nominal+d*(right-left)
                assert den==r['witness_D'] and den-debit+spare==r['lower_M']
                results.append(dict(sex=s,L=left,U=right,end=b,m=m,d=d,D_L=nominal,
                                    D_star=den,credit=debit,debit=spare,M=den-debit+spare))
        for right in (730,744):
            left=730 if right==730 else 720
            for g in [0,Q(1,2)]:
                k=2 if g else 1
                for err in (0,1,2,3,4,5,9,10,21,22,23,24):
                    # Previous timing table only runs through the first failure.
                    v,_,_,m,d=solve(*cases(x,y,left,right,900,err),g)
                    loss.append(dict(sex=s,L=left,U=right,delta=err,r=g,
                                     objective=k*v,M=m,D=d))
        # The four aligned examples shift one shared landmark, not each event.
        for a,b in ((720,890),(730,900),(731,913),(744,914)):
            v=fixed(x,y,a,b)
            ties.append(dict(sex=s,start=a,stop=b,M=v['min_joint'],D=v['gap'],share=v['ratio']))
    table(folder,'accounts',results)
    table(folder,'beyond_first',loss)
    table(folder,'calendar_examples',ties)
    # One change well inside the cap can break the flexible-landmark guarantee.
    xx,yy=groups['F']; xx=xx.copy();xx[xx.index(757)]=744
    v=stress(sorted(xx),yy,720,744,900)
    assert v['margin']<0
    print('One shift 757 to 744, F, new margin',v['margin'],v['witness_D'])
    # Check both interpretations of pooling.
    f,m=groups['F'],groups['M']
    pooled=fixed(sorted(f[0]+m[0]),sorted(f[1]+m[1]),730,900)
    assert (pooled['min_joint'],pooled['gap'])==(1587,3740)
    # Exact single-plan failure for all male grid points.
    xi,yi=m
    yl=yi[-9:]+yi[:-9]
    vals=[]
    for a in range(720,745):
        for b in range(890,915):
            day=[W(t,a,b)-W(s,a,b)for s,t in zip(xi,yl)]
            z=sum(p for s,t,p in zip(xi,yl,day)if min(s,t)>a)
            vals.append(Q(z,sum(day)))
    assert max(vals)==Q(646,1903)
    print('PASS pooled ratio 1587/3740 and common male counterexample',max(vals))


if __name__=='__main__':
    if not __debug__:raise SystemExit('Assertions required')
    run(ROOT/'results')
