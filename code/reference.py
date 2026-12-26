"""Short witnesses and explicit prices at the 730-day reference, without a solver."""
from fractions import Fraction as Q
import re
from cuts import data, W, table, ROOT


def prices(x,y,sex):
    if sex=='F':
        u=-302 if x<=10 else -288 if x<=24 else min(0,48-min(x,180),x-37)
        v=27 if y==0 else y-34 if y<=10 else min(y,180)-48
        return u,v,14
    u=-134 if x<=24 else min(0,46-min(x,180),56-x)
    v=0 if y==0 else y-36 if y<=10 else min(y,180)-46
    return u,v,10


def example(x,y,sex,count):
    # Positions are indexed from zero. Every age is relative to 720.
    n=len(x)
    used={};remain=list(range(n))
    def put(i,j,s):
        assert i not in used
        remain.remove(j)
        used[i]=(j,s)
    if sex=='F':
        for i in range(6):put(i,n-1-i,24 if i==5 else 10)
        put(6,0,10);put(7,1,0)
        for k in range(14):
            i=n-14+k;j=3+k
            assert x[i]==194 and 24<y[j]<=180
            put(i,j,24 if k<count-2 else 10)
    else:
        assert count==17
        for i in range(9):put(i,n-1-i,10)
        for i in range(4):put(9+i,i,10)
        put(13,4,0);put(14,5,0)
        for i in range(9):put(51+i,6+i,24)
        for i in range(6):put(15+i,31+i,0)
    for i in range(n):
        if i not in used:put(i,remain[0],10)
    assert sorted(j for j,s in used.values())==list(range(n))
    return [used[i]for i in range(n)]


def with_penalty(a,b,s,sex,penalty,left=False):
    # Just below the reference, the actual starts all differ from 10.
    diff=W(b,s,s+170)-W(a,s,s+170)
    entered=min(a,b)>s or (left and min(a,b)==s)
    cost=diff if entered else (-diff if sex=='F'else 0)
    return cost+penalty*int(left or s!=10)


def run(folder):
    u,v,g=prices(48,10,'F')
    assert u+v==-24==with_penalty(48,10,10,'F',g,left=True)
    assert with_penalty(48,10,10,'F',g-1,left=True)<u+v
    assert with_penalty(48,10,10,'F',g)==38
    full=[];summary=[]
    for sex,(xx,yy)in data().items():
        x=[W(t,720,914)for t in xx];y=[W(t,720,914)for t in yy]
        u,v,penalty=zip(*(prices(z,t,sex)for z,t in zip(x,y)))
        B=sum(u)+sum(v)
        assert len(set(penalty))==1
        assert B==(173 if sex=='F'else 170)
        for a in set(x):
            for b in set(y):
                p,q,g=prices(a,b,sex)
                for s in range(25):
                    for left in ([False,True] if s else [False]):
                        assert p+q<=with_penalty(a,b,s,sex,g,left)
        for z in ([12,13]if sex=='F'else [17]):
            plan=example(x,y,sex,z);M=D=0;slots=[]
            assert sum(s!=10 for j,s in plan)==z
            for i,(j,s) in enumerate(plan):
                assert 720+s not in (xx[i],yy[j])
                d=W(yy[j],720+s,890+s)-W(xx[i],720+s,890+s)
                m=d if min(xx[i],yy[j])>720+s else 0
                M+=m;D+=d
                assert prices(x[i],y[j],sex)[0]+prices(x[i],y[j],sex)[1]==(
                          (2*m-d if sex=='F'else m)+penalty[0]*(s!=10))
                full.append(dict(sex=sex,departures=z,slot=i+1,partner=j+1,control=xx[i],
                              loaded=yy[j],start=720+s,end=890+s,M=m,D=d))
                slots.append((x[i],y[j],s))
            g=2*M-D if sex=='F'else M
            assert g==B-penalty[0]*z
            summary.append(dict(sex=sex,moves=z,M=M,D=D,cost=g,intercept=B,slope=-penalty[0],
                                fractional=Q(B,60*penalty[0])))
            text=(ROOT/'formal/Reference.lean').read_text()
            body=text.split('def plan'+sex+str(z)+' : List Slot :=')[1].split(']')[0]
            assert slots==[tuple(map(int,m))for m in re.findall(r'⟨(\d+),(\d+),(\d+)⟩',body)]
    assert [(r['M'],r['D'],r['cost'])for r in summary]==[(998,1991,5),(984,1977,-9),(0,1417,0)]
    table(folder,'reference_plans',full)
    table(folder,'reference',summary)
    print('PASS elementary 730 prices, exact two-sided time limits and three tie-free witnesses')


if __name__=='__main__':
    if not __debug__:raise SystemExit('Assertions required')
    run(ROOT/'results')
