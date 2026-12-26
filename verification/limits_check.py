"""Recompute timing-power bounds from aggregated ages and exact chi-squared divergence."""
from collections import Counter
from fractions import Fraction as F
from pathlib import Path
import csv

BASE=Path(__file__).resolve().parents[1]


def read(name):
    with (BASE/name).open()as f:return list(csv.DictReader(f))


def laws(tag):
    p={int(i['day']):F(int(i['frequency']),60)for i in read('inputs/ages.csv')if i['group']==tag}
    assert sum(p.values())==1
    female=tag[1]=='F';loaded=len(tag)==3
    v=27 if female else 72
    def factor(day):
        z=max(0,min(day-730,170))
        if not loaded:
            a=170 if not z else max(F(z,2),v-F(z,2))if female else max(v,z)
        else:
            a=170-(v if not z else F(z,2)if female else z)
        return int(F(a,5)+F(1,2))
    tilt=F('1.01186'if female else '1.00717')
    weights={d:x*tilt**factor(d)for d,x in p.items()}
    s=sum(weights.values())
    return p,{d:x/s for d,x in weights.items()}


def verify():
    cases=read('results/power_timing.csv')
    assert len(cases)==13
    for sex in 'FM':
        x,y=laws('A'+sex),laws('A'+sex+'D')
        rows=read('results/reference_plans.csv')
        plans=[(12,F(9,14)),(13,F(5,14))]if sex=='F'else [(17,F(1))]
        crit=0;total=0
        for n,w in plans:
            chosen=[r for r in rows if r['sex']==sex and int(r['departures'])==n]
            assert len(chosen)==60 and sorted(int(r['slot'])for r in chosen)==list(range(1,61))
            assert sorted(int(r['partner'])for r in chosen)==list(range(1,61))
            for group,label in ((x,'control'),(y,'loaded')):
                assert Counter(int(r[label])for r in chosen)=={d:p*60 for d,p in group[0].items()}
            for r in chosen:
                u,v,a=int(r['control']),int(r['loaded']),int(r['start'])
                assert a in (720,730,744) and a not in (u,v)
                d=min(170,max(0,v-a))-min(170,max(0,u-a))
                m=d if u>a and v>a else 0
                total+=w*(2*m-d if sex=='F'else m)
                crit+=w*int(a!=730)/60
        assert total==0
        assert crit==(F(173,840) if sex=='F'else F(17,60))
        for case in cases:
            if case['sex']!=sex:continue
            beta=F(case['tolerance'])
            weight=beta/crit
            assert weight==F(case['empirical_weight']) and 0<=weight<=1
            product=1;floor=0
            for sign,dist in ((-1,x),(1,y)):
                p,q=dist
                mixed={d:weight*p[d]+(1-weight)*q[d]for d in p}
                assert sum(mixed.values())==1
                divergence=sum((p[d]-mixed[d])**2/mixed[d]for d in p)
                product*=1+divergence
                anchor=744 if sign==1 else 720
                floor+=sign*sum(mixed[d]*max(0,min(d-anchor,170))for d in p)
            assert floor>0 and abs(F(case['D_floor'])-floor)<F(1,10**12)
            variance=F(19,400)*(product**60-1)
            extra=F(case['second_moment_upper_6'])-F('0.05')
            if beta==crit:
                assert variance==extra==0
            else:
                assert 0<extra and (extra-F(1,10**6))**2<variance<=extra**2
    print('PASS 13 exact aggregate-law chi-squared checks and both empirical boundary plans')


if __name__=='__main__':
    if not __debug__:raise SystemExit('Assertions required')
    verify()
