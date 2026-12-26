"""Verify the coarsening result by a different problem on the two extreme tables.

No sorted split, level price or matched witness is imported. To prove that the
same limiting plan works for all completions, the diagonal assignment problem
uses joint credit on the *upper* table and single credit on the *lower* one,
evaluated at the same start for each pair. The lower bound uses the reverse
two tables, minimizing only M and maximizing only E.
"""
from pathlib import Path
from collections import Counter
from fractions import Fraction as F
import csv
import numpy as np
from direct import check


BASE=Path(__file__).resolve().parents[1]


def read(name):
    with (BASE/name).open()as f:return list(csv.DictReader(f))


def raw(x,yM,yE,mode,p=1,q=0):
    X=np.asarray(x,dtype=np.int64)[:,None]
    YM=np.asarray(yM,dtype=np.int64)[None,:]
    YE=np.asarray(yE,dtype=np.int64)[None,:]
    C=np.full((len(x),len(yM)),10**8,dtype=np.int64)
    for start in (range(720,745)if mode!='endpoints'else [720,744]):
        wt=lambda t:np.maximum(0,np.minimum(t,start+170)-start)
        a=wt(YM)-wt(X);b=wt(YE)-wt(X)
        for below in ([False,True]if mode=='real' and start>720 else [False]):
            cut=start-int(below)
            joint=np.where(np.minimum(X,YM)>cut,a,0)
            single=np.where(np.minimum(X,YE)>cut,0,b)
            np.minimum(C,p*joint-q*single,out=C)
    return check(C)[0]


def run():
    results=read('results/coarsening.csv')
    assert len(results)==6
    freq=read('inputs/ages.csv')
    def ages(g):
        return sorted(int(t['day'])for t in freq if t['group']==g for _ in range(int(t['frequency'])))
    for r in results:
        s=r['sex'];kind=r['mode'];loM=int(r['min_age_M']);loE=int(r['min_age_margin'])
        x=ages('A'+s);y=ages('A'+s+'D')
        M=int(r['M']);E=int(r['E'])
        assert loM>744 and loE>loM
        assert sum(t>=loM for t in y)==int(r['records_M'])
        assert sum(t>=loE for t in y)==int(r['records_margin'])
        assert raw(x,y,y,kind)==M and raw(x,y,y,kind,0,1)==-E
        def bounds(c):
            return ([min(z,c)for z in y],[914 if z>=c else z for z in y])
        lo,hi=bounds(loM)
        assert raw(x,lo,lo,kind)==raw(x,hi,hi,kind)==M
        changed=[t if t!=(901 if s=='F'else 891) else (902 if s=='F'else 889)for t in y]
        assert all((t==v or min(t,v)>=loM-1)for t,v in zip(y,changed))
        assert raw(x,changed,changed,kind)==int(r['M_example_at_one_less'])!=M
        lo,hi=bounds(loE)
        assert raw(x,lo,lo,kind)==M
        assert raw(x,hi,hi,kind,0,1)==-E
        assert raw(x,hi,lo,kind,1,1)==M-E  # one common limiting witness
        smaller=bounds(loE-1)[0]
        bad=int(r['E_max_at_one_less'])
        assert raw(x,smaller,smaller,kind)==M
        assert -raw(x,smaller,smaller,kind,0,1)==bad<E
        assert raw(x,smaller,smaller,kind,1,1)==M-bad
        left=[min(t,913) for t in x]
        assert raw(left,y,y,kind)==int(r['M_control_cap_913'])>M
        assert -raw(left,y,y,kind,0,1)==E
        print('PASS',s,kind,'treated entry cutoffs',loM,loE,
              'M and M-E on both extreme tables. Earlier cutoff loses',E-bad)
    print('PASS 78 dense assignment certificates for coarsened age ranges')


if __name__=='__main__':
    if not __debug__:raise SystemExit('Assertions required')
    run()
