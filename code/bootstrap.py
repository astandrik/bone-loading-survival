"""Independent within-arm resampling diagnostics. Percentiles are descriptive."""
import numpy as np
from cuts import data,table,ROOT,fixed,stress


def capped_total(sample,age):
    return np.minimum(sample,age).sum(axis=1)


def group(x,y,reps=100000,seed=2026122601,chunk=500):
    """An optimized formula for the common-cut and interval-cut bounds.

    When a bootstrap table lacks enough cap observations or enough interior
    records, use the full rank search. This is a fallback, not a discard rule.
    """
    rng=np.random.Generator(np.random.PCG64(seed))
    x=np.array(x,dtype=np.int64);y=np.array(y,dtype=np.int64)
    n=len(x)
    assert n==len(y) and reps%chunk==0 and n==60
    starts=np.arange(720,745);ends=np.arange(890,915)
    values=[]
    fallback=0
    for _ in range(reps//chunk):
        samples=rng.integers(0,n,size=(chunk,2,n))
        X=np.sort(x[samples[:,0,:]],axis=1)
        Y=np.sort(y[samples[:,1,:]],axis=1)
        counts=lambda a,t:np.stack([(a<=i).sum(axis=1)for i in t],axis=1)
        pref=lambda a,t:np.stack([capped_total(a,i) for i in t],axis=1)
        k=counts(X,starts);d=counts(Y,starts)
        E=pref(Y,ends)-pref(X,ends)
        S=pref(Y,starts)-pref(X,starts)
        pc=np.column_stack([np.zeros(chunk,dtype=int),np.cumsum(X,axis=1)])
        idx=np.arange(chunk)
        end_index=np.minimum(n,k+d)
        saved=pc[idx[:,None],end_index]-pc[idx[:,None],k]-d*starts[None,:]
        ok=(k[:,-1]<=(Y>=914).sum(axis=1))&((k[:,-1]+d[:,-1])<=(X<=890).sum(axis=1))
        D=E[:,None,:]-S[:,:,None]
        L=D-k[:,:,None]*(ends[None,None,:]-starts[None,:,None])+saved[:,:,None]
        # Flexible cuts can share a worst-case witness for both assertions
        # under the verified tail condition. D at that witness is not D_min.
        h=24
        first=d[:,0]
        m=k[:,-1]
        w=D[:,0,10]+first*h
        gain=np.maximum(0,900-np.maximum(720,X))
        loss=np.where(X<=744,gain,0).sum(axis=1)
        bonus=pc[idx,np.minimum(m+first,n)]-pc[idx,m]-744*first
        A=w-loss+bonus
        den_floor=D[:,0,10]-np.clip(744-X,0,h).sum(axis=1)
        margin=2*A-w
        for j in np.flatnonzero(~ok):
            fallback+=1
            xx=X[j].tolist();yy=Y[j].tolist()
            for r,a in enumerate(starts.tolist()):
                for c,b in enumerate(ends.tolist()):
                    v=fixed(xx,yy,a,b)
                    assert D[j,r,c]==v['gap']
                    L[j,r,c]=v['min_joint']
            alt=stress(xx,yy,720,744,900)
            A[j]=alt['lower_M'];margin[j]=alt['margin'];den_floor[j]=alt['min_D']
        # Spot-check the fast path against direct optimization on every batch.
        for j in (0,chunk-1):
            xx=X[j].tolist();yy=Y[j].tolist()
            for r,c in [(0,0),(10,10),(20,24),(24,0)]:
                assert L[j,r,c]==fixed(xx,yy,int(starts[r]),int(ends[c]))['min_joint']
            alt=stress(xx,yy,720,744,900)
            assert (A[j],margin[j],den_floor[j])==(alt['lower_M'],alt['margin'],alt['min_D'])
        val=dict(gap=D[:,10,10],joint=L[:,10,10],twice_joint_less_gap=2*L[:,10,10]-D[:,10,10],
                 min_grid_D=D.min(axis=(1,2)),min_grid_M=L.min(axis=(1,2)),
                 min_grid_margin=(2*L-D).min(axis=(1,2)),
                 pair_D_floor=den_floor,pair_M=A,pair_margin=margin)
        values.append(np.column_stack(list(val.values())))
    out=np.vstack(values)
    names=list(val)
    return {name:out[:,i]for i,name in enumerate(names)},fallback


def run(folder):
    rows=[]
    for i,(sex,(x,y)) in enumerate(data().items()):
        seed=2026122601+i
        v,bad=group(x,y,seed=seed)
        for name,a in v.items():
            q=np.quantile(a/60,[.025,.5,.975],method='linear')
            positive=a>0
            denom='all'
            if name in ('twice_joint_less_gap','min_grid_margin','pair_margin'):
                flag={'twice_joint_less_gap':'gap','min_grid_margin':'min_grid_D','pair_margin':'pair_D_floor'}[name]
                denom=flag
                positive &= v[flag]>0
            row=dict(sex=sex,seed=seed,stat=name,require_positive=denom,
                     N=len(a),positive=int(positive.sum()),fraction=f'{positive.mean():.5f}',
                     q025=f'{q[0]:.5f}',median=f'{q[1]:.5f}',q975=f'{q[2]:.5f}',fallback=bad)
            rows.append(row)
            print(sex,name,row['fraction'],row['q025'],row['q975'],bad,flush=True)
    table(folder,'bootstrap',rows)


if __name__=='__main__':
    if not __debug__:raise SystemExit('Assertions required')
    run(ROOT/'results')
