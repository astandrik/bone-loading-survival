"""Dense independent checks of direction, crossing and signed-share certificates."""
from pathlib import Path
from fractions import Fraction as F
import csv
import numpy as np
from direct import check

ROOT=Path(__file__).resolve().parents[1]


def rows(name):
    with (ROOT/name).open()as f:return list(csv.DictReader(f))


def best(matrix):
    assert matrix.dtype==np.int64
    return check(matrix)[0]


def run():
    raw=rows('inputs/ages.csv')
    def ages(g):
        return np.array(sorted(int(i['day'])for i in raw if i['group']==g
                        for _ in range(int(i['frequency']))),dtype='int64')
    for sex in 'FM':
        d0,=[r for r in rows('results/direction.csv')if r['sex']==sex]
        x=ages('A'+sex)[:,None];y=ages('A'+sex+'D')[None,:]
        D=np.clip(y-730,0,170)-np.clip(x-730,0,170)
        M=D*((x>730)&(y>730))
        harm=(x>y).astype('int64');ctrl=((x>730)&(y<=730)).astype('int64')
        assert int(np.trace(D))==int(d0['D'])
        for kind,penalty in [('directional',harm),('entry_monotone',ctrl),
                             ('unrestricted',np.zeros_like(harm))]:
            # A feasible sorted pairing exists. A forbidden edge costs
            # more than the possible range of two total assignments.
            val,J,_,_=check(M+25000*penalty)
            assert penalty[np.arange(60),J].sum()==0
            assert val==int(d0[kind])
        if sex!='M':continue
        raw_witness=rows('results/harm_plans.csv')
        assert len(raw_witness)==120
        for label,C0,base,n0,n1 in [('all',harm,1376,4,5),('single',ctrl,1094,2,3)]:
            A=M+141*C0
            assert best(A)==base
            assert best(61*A-C0)==61*base-n1
            assert best(61*A+C0)==61*base+n0
            c=F(base-int(d0['D'])//2,141)
            assert n0<c<n1
        for k in (2,3):
            v=[r for r in raw_witness if int(r['control_only_budget'])==k]
            I,J=np.array([int(r['slot'])-1 for r in v]),np.array([int(r['partner'])-1 for r in v])
            assert list(sorted(I))==list(sorted(J))==list(range(60))
            assert int(harm[I,J].sum())==k+2 and int(ctrl[I,J].sum())==k
            assert int(M[I,J].sum())==1094-141*k
        for mode in ['real','integer','endpoints']:
            C=np.full((60,60),10**9,dtype='int64')
            for s in (range(720,745) if mode!='endpoints' else (720,744)):
                dd=np.clip(y-s,0,170)-np.clip(x-s,0,170)
                for left in ([0,1]if mode=='real' and s>720 else [0]):
                    joint=dd*(np.minimum(x,y)>s-left)
                    C=np.minimum(C,1141*joint+169*dd)
            assert best(C)==0
        plan=rows('results/male_negative.csv')
        I=[int(r['slot'])-1 for r in plan]
        J=[int(r['partner'])-1 for r in plan]
        S=np.array([int(r['start'])for r in plan])
        assert sorted(I)==sorted(J)==list(range(60)) and set(S)=={720,744}
        dx=np.clip(y[0,J]-S,0,170)-np.clip(x[I,0]-S,0,170)
        assert dx.sum()==1141 and dx[np.minimum(x[I,0],y[0,J])>S].sum()==-169
    print('PASS no-harm bounds, both critical fractions and three negative-ratio minima')


if __name__=='__main__':
    if not __debug__:raise SystemExit('Assertions required')
    run()
