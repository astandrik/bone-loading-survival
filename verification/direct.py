"""Dense independent check. No rank, dual-price or three-mode code imported.

An assignment solver proposes a permutation. Integer difference constraints
then certify the global assignment lower bound, including for fractional plans.
"""
from pathlib import Path
import numpy as np
from scipy.optimize import linear_sum_assignment
from fractions import Fraction
import csv
import sys

ROOT=Path(__file__).resolve().parents[1]


def read(name):
    with (ROOT/name).open() as f:
        return list(csv.DictReader(f))


def check(C):
    assert C.dtype==np.int64
    n=len(C)
    I,J=linear_sum_assignment(C)
    assert np.array_equal(I,np.arange(n)) and np.array_equal(np.sort(J),I)
    # Potentials for columns. On each chosen edge require equality.
    R=C-C[I,J,None]
    v=np.zeros(n,dtype=np.int64)
    for _ in range(n):
        z=np.minimum(v,(R+v[J,None]).min(axis=0))
        if (z==v).all():break
        v=z
    u=C[I,J]-v[J]
    assert (u[:,None]+v[None,:]<=C).all()
    val=int(u.sum()+v.sum())
    assert val==int(C[I,J].sum())
    return val,J,u,v


def raw(x,y,l,h,b,err,k):
    """k=0 gives M, k=1 gives 2M-D. Direct flag cases for integer event boxes."""
    x0=x[:,None]-err;x1=x[:,None]+err
    y0=y[None,:]-err;y1=y[None,:]+err
    bound=np.full((len(x),len(y)),10**8,dtype=np.int64)
    for a in range(l,h+1):
        def w(t):return np.maximum(0,np.minimum(t,b)-a)
        if not err:
            d=w(y1)-w(x1)
            p=((k+1)*((x1>a)&(y1>a))-k)*d
        else:
            p=np.minimum.reduce([
                np.where((x1>a)&(y1>a),w(np.maximum(a+1,y0))-w(x1),10**8),
                np.where((x0<=a)&(y1>a),-k*w(y1),10**8),
                np.where((x1>a)&(y0<=a),k*w(np.maximum(a+1,x0)),10**8),
                np.where((x0<=a)&(y0<=a),0,10**8)])
        bound=np.minimum(bound,p)
    assert np.max(bound)<10**8
    return bound


def direct_ratio(x,y,l,u,b,ratio):
    k=ratio.numerator;n=ratio.denominator
    cases=[]
    for a in range(l,u+1):
        d=np.maximum(0,np.minimum(y[None,:],b)-a)-np.maximum(0,np.minimum(x[:,None],b)-a)
        cases.append((n*((x[:,None]>a)&(y[None,:]>a))-k)*d)
    return check(np.minimum.reduce(cases))[0]



def validate(C,rows,expected):
    """A permutation and dual witnesses for the claimed cost. Ties are free."""
    n=len(C);rows=sorted(rows,key=lambda p:int(p['i']))
    assert [int(r['i']) for r in rows]==list(range(1,n+1))
    J=[int(r['permutation'])-1 for r in rows]
    assert sorted(J)==list(range(n))
    u=[int(r['row_potential'])for r in rows]
    v=[int(r['column_potential_at_i'])for r in rows]
    assert all(a+b<=int(C[i,j]) for i,a in enumerate(u)for j,b in enumerate(v))
    assert sum(u)+sum(v)==sum(int(C[i,j])for i,j in enumerate(J))==expected


def variants(C,rows,cost):
    """Alternate optimum at equal ages, repeated column and invalid price."""
    same=[r.copy()for r in sorted(rows,key=lambda r:int(r['i']))]
    assert np.array_equal(C[7,:],C[8,:])
    a,b=same[7],same[8]
    a['permutation'],b['permutation']=b['permutation'],a['permutation']
    assert same!=rows
    validate(C,same,cost)
    for key in ['permutation','row_potential']:
        bad=[r.copy()for r in same]
        bad[7][key]=bad[8][key] if key=='permutation' else int(bad[7][key])+1
        try:validate(C,bad,cost)
        except AssertionError:continue
        raise AssertionError('An invalid certificate passed')
    print('PASS tied optimal assignment accepted, duplicate partner and altered price rejected')

def run():
    ages=read('inputs/ages.csv')
    fixed=read('results/grid.csv');paired=read('results/paired.csv')
    tests=read('results/timing.csv'); joint=read('results/shared.csv')
    radius=read('results/radius.csv')
    cnt=0;cert=[]
    saved=read('verification/shared_dual.csv')
    assert len(saved)==240
    for sex in ['F','M']:
        def group(label):
            return np.array(sorted(int(r['day']) for r in ages if r['group']==label
                            for _ in range(int(r['frequency']))),dtype=np.int64)
        x=group('A'+sex);y=group('A'+sex+'D')
        assert len(x)==len(y)==60
        together=np.zeros((60,60),dtype=np.int64)
        at_900=together.copy()
        for r in fixed:
            if r['sex']!=sex:continue
            a,b=int(r['start']),int(r['end'])
            d=np.maximum(0,np.minimum(y[None,:],b)-a)-np.maximum(0,np.minimum(x[:,None],b)-a)
            low=a-int(r['side']=='left')
            C=d*((x[:,None]>low)&(y[None,:]>low))
            assert check(C)[0]==int(r['min_joint'])
            assert -check(-C)[0]==int(r['max_joint'])
            assert np.trace(d)==int(r['gap'])
            cnt+=2
            if r['side']=='at':
                together+=C
                if b==900:at_900+=C
        for kind,C in [('grid',together),('single',at_900)]:
            val,J,U,V=check(C);cnt+=1
            row,=[r for r in joint if r['sex']==sex and r['window']==kind]
            assert val==int(row['minimum_of_sum'])
            saved_case=[p for p in saved if p['sex']==sex and p['scope']==kind]
            validate(C,saved_case,val)
            if sex=='F' and kind=='grid':variants(C,saved_case,val)
            for i in range(len(x)):
                cert.append(dict(sex=sex,scope=kind,i=i+1,permutation=int(J[i]+1),
                                  row_potential=int(U[i]),column_potential_at_i=int(V[i])))
        for t in paired:
            if t['sex']!=sex:continue
            l,u,b=map(int,(t['left'],t['right'],t['end']))
            assert check(raw(x,y,l,u,b,0,0))[0]==int(t['lower_M'])
            assert check(raw(x,y,l,u,b,0,1))[0]==int(t['margin'])
            assert direct_ratio(x,y,l,u,b,Fraction(t['lower_ratio']))==0
            cnt+=3
        for t in tests:
            if t['sex']!=sex:continue
            k=int(t['claim']=='majority')
            l,u,e=map(int,(t['left'],t['right'],t['delta']))
            val=check(raw(x,y,l,u,900,e,k))[0]
            assert val==(1+k)*Fraction(t['lower']),(sex,l,u,e,k,val,t)
            cnt+=1
        for t in radius:
            if t['sex']!=sex:continue
            for flag,col in [(0,'M'),(1,'margin')]:
                assert check(raw(x,y,int(t['left']),int(t['right']),900,0,flag))[0]==int(t[col])
                cnt+=1
    assert cnt==5492,cnt
    if len(sys.argv)>1:
        with Path(sys.argv[1]).open('x',newline='')as f:
            w=csv.DictWriter(f,fieldnames=list(cert[0]),lineterminator='\n')
            w.writeheader();w.writerows(cert)
    print('PASS',cnt,'integer dual/primal assignment values, including left limits and error boxes')


if __name__=='__main__':
    if not __debug__:raise SystemExit('Assertions required')
    run()
