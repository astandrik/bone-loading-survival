"""An eligibility graph for a single plan that attains all individual window minima."""
from bisect import bisect_right
from collections import defaultdict
from cuts import ROOT,table,data


def layer_matrix(x,y,windows,ties='first'):
    """Integrated binary defects using two rectangle updates per layer.
    Returns the sum of separate minima and a nonnegative excess-cost matrix.
    """
    assert ties in ('first','last','odd','even')
    n=len(x)
    assert n==len(y) and sorted(x)==list(x)and sorted(y)==list(y)
    split=defaultdict(list)
    for a,b,w in windows:
        assert a<b and w>0
        split[a].append((b,w))
    cost=[[0]*(n+1) for _ in range(n+1)]
    def add(i,k,j,l,v):
        cost[i][j]+=v;cost[i][l]-=v;cost[k][j]-=v;cost[k][l]+=v
    separate=0
    for a,stops in split.items():
        m=bisect_right(x,a);d=bisect_right(y,a)
        last=max(b for b,w in stops)
        knots=sorted({a}|{b for b,w in stops}|{t for t in list(x)+list(y)if a<t<last})
        for t,next_t in zip(knots,knots[1:]):
            k=bisect_right(x,t);l=bisect_right(y,t)
            v=(next_t-t)*sum(w for b,w in stops if b>t)
            bound=min(m,n-l,k-d)
            separate+=v*(k-l-bound)
            active=[i for i,value in enumerate([m,n-l,k-d]) if value==bound]
            last_tie=ties=='last'or (ties=='odd'and a%2==1)or (ties=='even' and a%2==0)
            row=active[-1] if last_tie else active[0]
            if row==0:
                add(0,m,0,l,v);add(k,n,0,d,v)
            elif row==1:
                add(m,n,l,n,v);add(k,n,0,d,v)
            else:
                add(m,k,d,n,v);add(0,m,d,l,v)
    for i in range(n):
        for j in range(n):
            if i:cost[i][j]+=cost[i-1][j]
            if j:cost[i][j]+=cost[i][j-1]
            if i and j:cost[i][j]-=cost[i-1][j-1]
            assert cost[i][j]>=0
    return separate,[row[:n]for row in cost[:n]]


def hall(matrix):
    """Zero-edge matching and a same-size obstruction in the opposite direction."""
    n=len(matrix)
    nbr=[[j for j,w in enumerate(row)if w==0]for row in matrix]
    match={}
    def augment(i,seen):
        for j in nbr[i]:
            if j in seen:continue
            seen.add(j)
            if j not in match or augment(match[j],seen):
                match[j]=i
                return True
        return False
    for i in range(n):augment(i,set())
    assert len(set(match.values()))==len(match)
    assert all(matrix[i][j]==0 for j,i in match.items())
    chosen=set(range(n))-set(match.values())
    while True:
        neighbors={j for i in chosen for j in nbr[i]}
        assert neighbors<=set(match)
        enlarged=chosen|{match[j]for j in neighbors}
        if enlarged==chosen:break
        chosen=enlarged
    assert len(chosen)-len(neighbors)==n-len(match)
    return len(match),sorted(chosen),sorted(neighbors)


def nest(x,y,perm):
    """Rearrange a permutation so all positive intervals nest and losses stay ordered."""
    p=list(perm)
    assert sorted(p)==list(range(len(x)))
    while True:
        plus=[i for i,j in enumerate(p)if x[i]<y[j]]
        conflict=next(((i,k)for i,k in zip(plus,plus[1:])if y[p[i]]<y[p[k]]),None)
        if not conflict:break
        i,k=conflict
        p[i],p[k]=p[k],p[i]
    rest=[i for i,j in enumerate(p)if x[i]>=y[j]]
    for i,j in zip(rest,sorted(p[i]for i in rest)):p[i]=j
    assert all(x[i]<y[p[i]] for i in plus)
    assert all(x[i]>=y[p[i]] for i in rest)
    assert all(y[p[i]]>=y[p[k]]for i,k in zip(plus,plus[1:]))
    return p


def run(folder):
    import csv
    with (folder/'shared.csv').open()as f:targets=list(csv.DictReader(f))
    with (ROOT/'verification/shared_dual.csv').open()as f:cert=list(csv.DictReader(f))
    summary=[];plans=[];sensitivity=[]
    for sex,(x,y)in data().items():
        for key,ends in [('grid',range(890,915)),('single',[900])]:
            windows=[(k,b,1)for k in range(720,745)for b in ends]
            lower,S=layer_matrix(x,y,windows)
            t,=[r for r in targets if r['sex']==sex and r['window']==key]
            assert lower==int(t['sum_of_minima'])
            v=sorted([r for r in cert if r['sex']==sex and r['scope']==key],key=lambda r:int(r['i']))
            p=[int(i['permutation'])-1 for i in v]
            total=int(t['minimum_of_sum'])
            def cost(r):return sum(S[i][j]for i,j in enumerate(r))
            if key=='grid':
                for rule in ['first','last','odd','even']:
                    alt,A=layer_matrix(x,y,windows,ties=rule)
                    h=hall(A)[0]
                    assert alt==lower and h<60
                    # A difference of row and column potentials has constant
                    # sum along every assignment. Check its entire matrix.
                    dif=[[A[i][j]-S[i][j]for j in range(60)]for i in range(60)]
                    assert all(dif[i][j]==dif[i][0]+dif[0][j]-dif[0][0]
                               for i in range(60)for j in range(60))
                    assert sum(dif[i][i]for i in range(60))==0
                    sensitivity.append(dict(sex=sex,rule=rule,maximum_zero_matching=h,
                                            deficiency=60-h,total_excess=total-lower))
            ordered=nest(x,y,p)
            assert cost(p)==cost(ordered)==total-lower
            q,witness,partners=hall(list(zip(*S)))
            assert q==hall(S)[0] and q<60
            def show(v):return ' '.join(str(z)for z in v)
            summary.append(dict(sex=sex,scope=key,lower=lower,excess=total-lower,
                maximum_zero_matching=q,deficiency=60-q,loaded_slots=show([i+1 for i in witness]),
                control_slots=show([i+1 for i in partners]),loaded=show([y[i]for i in witness]),
                neighbors=show([x[i]for i in partners])))
            for i,j in enumerate(ordered):
                plans.append(dict(sex=sex,scope=key,slot=i+1,partner=j+1,
                                  control=x[i],loaded=y[j],defect=S[i][j]))
    table(folder,'compatibility',summary)
    table(folder,'nested',plans)
    table(folder,'active_rows',sensitivity)
    print('PASS Hall witnesses and nested equal-cost assignments')


if __name__=='__main__':
    if not __debug__:raise SystemExit('Assertions required')
    run(ROOT/'results')
