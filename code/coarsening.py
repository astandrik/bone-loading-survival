"""Which upper event ages are needed to preserve the fixed-duration calculation?

A cutoff c retains every age below c exactly and only the information t >= c
for each other record. One arm changes at a time. The other arm stays fixed.
There is no estimated or assumed distribution for the missing tail.
"""
from cuts import ROOT,table,data,W
from duration_dual import certify
from split import solve

H=24
WID=170
TOP=H+WID
ORIGIN=720


def edge(x,y,s,left=False):
    d=min(WID,max(y-s,0))-min(WID,max(x-s,0))
    both=s<min(x,y) if not left else s<=min(x,y)
    return (d,0) if both else (0,d)


def endpoints(x,y,mode):
    starts=range(H+1) if mode!='endpoints' else (0,H)
    vals=[edge(x,y,s,left)for s in starts for left in (
          (False,True)if s and mode=='real'else (False,))]
    return min(a for a,b in vals),max(b for a,b in vals)


def plan_value(plan,x,y):
    return tuple(map(sum,zip(*(edge(x[i],y[j],s,left)for i,j,s,left in plan))))


def keeps(q,x,y,c,mode,both):
    """A lower certificate and a common plan suffice at every completion.

    When y >= c > H both the joint and single credit on a fixed edge are
    nondecreasing in y. It suffices to test the corresponding two extremes.
    """
    assert H<c<=TOP
    lo=[min(t,c) for t in y]
    hi=[t if t<c else TOP for t in y]
    for i,u in enumerate(x):
        for j in range(len(y)):
            assert q['my'][j]-q['mx'][i]<=endpoints(u,lo[j],mode)[0]
            if both:assert q['ex'][i]+q['ey'][j]>=endpoints(u,hi[j],mode)[1]
    for z in (lo,hi):
        M,E=plan_value(q['slots'],x,z)
        assert M==q['M']
        if both:assert E==q['D']-M


def analyze(sex,x,y,mode):
    q=certify(x,y,H,WID,mode)
    M=q['M'];E=q['D']-M
    a=182 if sex=='F'else 170
    b=TOP if mode=='endpoints'else (193 if sex=='F'else 178)
    keeps(q,x,y,a,mode,False)
    keeps(q,x,y,b,mode,True)
    # Failure if c is reduced by one day. The offending completion remains
    # permitted at every earlier cutoff because the ambiguity sets are nested.
    before,after=(181,182) if sex=='F'else (171,169)
    assert y.count(before)==1 and min(before,after)==a-1
    changed=sorted(after if t==before else t for t in y)
    M_bad=solve(x,changed,H,WID,mode)[0]
    assert M_bad==M+(1 if sex=='F'else -1)
    # Single-credit obstruction. At the smaller cutoff, capping every late
    # age one day sooner forces a strict loss on each binding early control.
    lo=[min(t,b-1) for t in y]
    early=[i for i,t in enumerate(x)if t<=H and
           (H if mode=='endpoints' and t else t)==b-WID]
    assert early and b-1>=a
    for i,u in enumerate(x):
        for j,v in enumerate(lo):
            ml,eu=endpoints(u,v,mode)
            assert ml>=q['my'][j]-q['mx'][i]
            assert eu<=q['ex'][i]+q['ey'][j]-int(i in early)
    newM,newE=plan_value(q['slots'],x,lo)
    assert newM==M and newE==E-len(early)
    # Controls need the entire age range through the cap.
    capped=[min(t,TOP-1)for t in x]
    other=certify(capped,y,H,WID,mode)
    assert other['M']>M and other['D']-other['M']==E
    return dict(sex=sex,mode=mode,M=M,E=E,
                min_age_M=ORIGIN+a,records_M=sum(t>=a for t in y),
                min_age_margin=ORIGIN+b,records_margin=sum(t>=b for t in y),
                M_bad_direction='move_901_to_902' if sex=='F'else 'move_891_to_889',
                M_example_at_one_less=M_bad,E_max_at_one_less=newE,
                min_age_M_controls=ORIGIN+TOP,M_control_cap_913=other['M'])


def run():
    out=[]
    for sex,(xx,yy)in data().items():
        x=[W(t,720,914)for t in xx];y=[W(t,720,914)for t in yy]
        for mode in ('integer','real','endpoints'):out.append(analyze(sex,x,y,mode))
    table(ROOT/'results','coarsening',out)
    print('PASS tail-invariance certificates and one-day failure witnesses')


if __name__=='__main__':
    if not __debug__:raise SystemExit('Assertions required')
    run()
