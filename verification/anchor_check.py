"""Check all timing-break certificates without any optimization library.

Reconstruct both witness permutations and inspect every dual inequality at every
integer knot and at its left limit. Then obtain a whole-record witness by
restoring selected starts from the second permutation to the reference.
"""
from pathlib import Path
from fractions import Fraction as Q
from math import ceil
from collections import defaultdict
import csv
import sys

ROOT=Path(__file__).resolve().parents[1]


def rows(name):
    with (ROOT/name).open()as f:return list(csv.DictReader(f))


def output(name,values,generate):
    f=ROOT/'results'/(name+'.csv')
    if generate:
        with f.open('x',newline='') as h:
            w=csv.DictWriter(h,fieldnames=list(values[0]),lineterminator='\n')
            w.writeheader();w.writerows(values)
    else:
        assert rows('results/'+name+'.csv')==[{k:str(v)for k,v in row.items()}for row in values]


def scores(x,y,a,left=False):
    # Raw event ages. A tie enters only on the left limit.
    d=min(max(a,y),a+170)-min(max(a,x),a+170)
    m=d if min(x,y)>a or (left and min(x,y)==a)else 0
    return (m,d,2*m-d)


def verify(generate=False):
    inp=rows('inputs/ages.csv')
    cases=rows('results/anchor.csv')
    edges=defaultdict(list)
    for p in rows('results/anchor_certificate.csv'):
        edges[p['case']].append({k:int(v)for k,v in p.items()})
    assert len(edges)==len(cases)==100
    assert len({v['case'] for v in cases})==100
    assert {(s,d,a)for s in 'FM' for d in ['integer','real'] for a in range(720,745)}=={
        (v['sex'],v['dates'],int(v['reference']))for v in cases}
    def ages(tag):
        return sorted(int(v['day']) for v in inp if v['group']==tag for _ in range(int(v['frequency'])))
    whole=[];example=[];bounds={};count=0
    for sex in 'FM':
        x=ages('A'+sex);y=ages('A'+sex+'D')
        assert len(x)==len(y)==60
        idx=2 if sex=='F'else 0
        # All possible starts, with no move cost. Taking a minimum that
        # includes the reference is valid since the move penalty is positive.
        values={}
        for a in set(x):
            for b in set(y):
                grid=[scores(a,b,s)[idx]for s in range(720,745)]
                left=[scores(a,b,s,True)[idx]for s in range(721,745)]
                values[a,b]=(grid,min(grid),min(grid+left))
        for row in cases:
            if row['sex']!=sex:continue
            assert row['objective']==('2M-D' if idx==2 else 'M')
            c=row['case'];pts=edges[c];r=int(row['reference'])
            mode=row['dates']
            assert len(pts)==60 and [v['slot'] for v in pts]==list(range(1,61))
            assert int(row['left_limits'])==0
            a=int(row['lambda_num']);b=int(row['lambda_den'])
            assert a>0 and b>0
            target=sum(p['u']+p['v']for p in pts)
            slots=Q(row['slots'])
            assert slots==Q(target,a) and Q(row['share'])==slots/60
            for i,X in enumerate(x):
                for j,Y in enumerate(y):
                    g,u,h=values[X,Y]
                    price=pts[i]['u']+pts[j]['v']
                    assert price<=b*g[r-720]
                    assert price<=b*(h if mode=='real'else u)+a
                    count+=1
            cand=[]
            for plan in ['first','second']:
                assert sorted(p[plan+'_partner']for p in pts)==list(range(1,61))
                desc=[];val=z=0
                for i,p in enumerate(pts):
                    j=p[plan+'_partner']-1;start=p[plan+'_start']
                    assert 720<=start<=744 and p[plan+'_left']==0
                    s=scores(x[i],y[j],start)[idx]
                    val+=s;z+=int(start!=r)
                    assert b*s+a*(start!=r)==p['u']+pts[j]['v']
                    if start!=r:desc.append((scores(x[i],y[j],r)[idx]-s,i))
                assert z==int(row[plan+'_moves']) and val==int(row[plan+'_margin'])
                assert a*z+b*val==target
                cand.append((z,val))
            (m,v),(n,u)=cand;mix=Q(row['second_weight'])
            assert n>m and v>0>=u and 0<mix<=1
            assert m+mix*(n-m)==slots and v+mix*(u-v)==0
            if mode=='real':
                assert bounds[sex,r]==slots
                continue
            bounds[sex,r]=slots
            k=ceil(slots)
            assert target-a*(k-1)>0
            restore=sorted(i for _,i in sorted(desc)[:n-k])
            M=D=z=0
            for i,p in enumerate(pts):
                j=p['second_partner']-1
                start=r if i in restore else p['second_start']
                step,gap,_=scores(x[i],y[j],start)
                M+=step;D+=gap;z+=int(start!=r)
                if r==730:
                    example.append(dict(sex=sex,control_slot=i+1,loaded_slot=j+1,control=x[i],loaded=y[j],
                                        start=start,end=start+170,contribution=step,difference=gap))
            margin=2*M-D if idx==2 else M
            assert D>0 and z==k and margin<=0
            whole.append(dict(sex=sex,reference=r,objective=row['objective'],critical_share=slots/60,
                              minimum_moves=k,M=M,D=D,margin=margin,
                              restore_in_second=' '.join(str(i+1)for i in restore)))
    assert count==360000 and len(whole)==50 and len(example)==120
    assert bounds['F',730]/60==Q(173,840) and bounds['M',730]/60==Q(17,60)
    assert bounds['F',720]/60==Q(44,1365) and bounds['M',720]/60==Q(3,40)
    output('anchor_whole',whole,generate)
    output('anchor_reference_witness',example,generate)
    print('PASS 100 threshold certificates, 360000 edge checks, 50 whole-record thresholds')


if __name__=='__main__':
    if not __debug__:raise SystemExit('Assertions required')
    verify(sys.argv[1:]==['--new'])
