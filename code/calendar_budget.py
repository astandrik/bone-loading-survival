"""Minimum mass of timing exceptions that defeats a strictly positive empirical margin.

A multiplier charges one unit to a pair using any start other than a fixed
reference. Intersect supporting lines until two feasible permutations bracket
zero on the same support. Integer potentials and both plans are exported.
"""
import csv
import sys
import numpy as np
from scipy.optimize import linear_sum_assignment
from fractions import Fraction as Q
from cuts import ROOT, table, data


def matrix(x,y,s,majority,left=False):
    fx=np.minimum(170,np.maximum(x-s,0))
    fy=np.minimum(170,np.maximum(y-s,0))
    both=(x>=s)&(y>=s) if left else (x>s)&(y>s)
    return (both.astype('int64')*(1+majority)-majority)*(fy-fx)


def assignment(cost):
    n=len(cost)
    i,j=linear_sum_assignment(cost)
    assert np.array_equal(i,np.arange(n))
    # Tightness along the selected edges substitutes out column potentials.
    delta=cost[:,j]-cost[i,j][None,:]
    u=np.zeros(n,dtype='int64')
    for step in range(n+1):
        nxt=np.minimum(u,(delta+u[None,:]).min(axis=1))
        if np.array_equal(nxt,u):break
        u=nxt
    v=np.zeros_like(u)
    v[j]=cost[i,j]-u
    assert (u[:,None]+v<=cost).all()
    assert int(u.sum()+v.sum())==int(cost[i,j].sum())
    return j,u,v


def lower_envelope(A,B,degree):
    n=len(A);I=np.arange(n)
    def opt(lam,origin=False):
        a,b=lam.numerator,lam.denominator
        C=b*A if origin else np.minimum(b*A,b*B+a)
        J,U,V=assignment(C)
        use=(b*B[I,J]+a<b*A[I,J]) if not origin else np.zeros(n,dtype=bool)
        z=int(use.sum());val=int(np.where(use,B[I,J],A[I,J]).sum())
        points=np.where(use,degree[I,J],-1)
        assert val*b+z*a==int(U.sum()+V.sum())
        return (z,val,J,points),U,V
    L=opt(Q(),True)[0];R=opt(Q())[0]
    assert L[1]>0>=R[1]
    for _ in range(n+1):
        z,c=L[:2];w,d=R[:2]
        lam=Q(c-d,w-z)
        P,U,V=opt(lam)
        s,b=P[:2]
        assert b+lam*s<=c+lam*z
        if b+lam*s==c+lam*z:
            mix=Q(c,c-d)
            assert 0<mix<=1 and c+mix*(d-c)==0
            return L,R,U,V,lam,mix
        assert z<s<w
        if b>0:L=P
        else:R=P
    raise AssertionError('Incomplete lower envelope')


def run(folder,verify=False):
    summary=[];cert=[]
    for sex,(xx,yy)in data().items():
        x=np.array(xx,dtype='int64')[:,None];y=np.array(yy,dtype='int64')[None,:]
        flag=int(sex=='F')
        L=[(a,False)for a in range(720,745)]
        arrays=[matrix(x,y,a,flag)for a,_ in L]
        for mode in ('integer','real'):
            choices=L+([(a,True)for a in range(721,745)]if mode=='real'else [])
            mat=arrays+[matrix(x,y,a,flag,True) for a,g in choices if g]
            B=np.min(mat,axis=0);degree=np.argmin(mat,axis=0)
            for k,A in enumerate(arrays):
                ref=720+k
                left,right,U,V,lam,mix=lower_envelope(A,B,degree)
                z,c=left[:2];w,d=right[:2]
                threshold=z+mix*(w-z)
                assert threshold*lam.denominator!=0
                assert threshold*lam==Q(int(U.sum()+V.sum()),lam.denominator)
                count=0;index=len(summary)+1
                for i in range(60):
                    row=dict(case=index,slot=i+1,u=int(U[i]),v=int(V[i]))
                    for name,item in [('first',left),('second',right)]:
                        j,t=item[2][i],item[3][i]
                        a,g=choices[t]if t>=0 else (ref,False)
                        count+=int(g)
                        row[name+'_partner']=int(j)+1;row[name+'_start']=a;row[name+'_left']=int(g)
                    cert.append(row)
                summary.append(dict(case=index,sex=sex,dates=mode,reference=ref,
                          objective='2M-D'if flag else 'M',first_moves=z,first_margin=c,
                          second_moves=w,second_margin=d,lambda_num=lam.numerator,
                          lambda_den=lam.denominator,second_weight=mix,slots=threshold,
                          share=threshold/60,left_limits=count))
            selected=summary[-25:]
            low=min(selected,key=lambda v:v['share']);hi=max(selected,key=lambda v:v['share'])
            print(sex,mode,[(u['reference'],str(u['share']),float(u['share']),u['left_limits'])
                            for u in [low,selected[10],hi]])
    assert len(summary)==100 and len(cert)==6000
    if verify:
        with (folder/'anchor.csv').open()as f:
            supplied=list(csv.DictReader(f))
        def key(r):return (r['sex'],r['dates'],int(r['reference']),r['objective'])
        assert len(supplied)==100
        assert {key(r):r['share']for r in summary}=={key(r):Q(r['share'])for r in supplied}
        print('PASS 100 shift thresholds freshly solved, independent of tie breaking')
    else:
        table(folder,'anchor',summary)
        table(folder,'anchor_certificate',cert)
        print('PASS 100 exact shift thresholds with supporting permutations')


if __name__=='__main__':
    if not __debug__:raise SystemExit('Assertions required')
    if sys.argv[1:]not in ([],['--check']):raise SystemExit('Expected --check or no arguments')
    run(ROOT/'results',sys.argv[1:]==['--check'])
