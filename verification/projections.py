"""Compare every embedded duration witness and the printed age lists to the frequency table.

Only data checks are performed here. The external workbook and the formal
proof are checked separately. No optimization code is imported.
"""
from pathlib import Path
import re,csv
from collections import Counter
ROOT=Path(__file__).resolve().parents[1]


def read(label):
    with (ROOT/label).open()as f:return list(csv.DictReader(f))


def compare(text,raw,arms):
    count=0;ties=0
    totals=read('results/duration_dual.csv')
    assert len(totals)==6
    for r in totals:
        s=r['sex'];mode=r['mode']
        name=s+{'integer':'Whole','real':'Closure','endpoints':'Ends'}[mode]
        body=text.split('def p'+name+' : List Slot :=')[1].split(']')[0]
        pts=re.findall(r'⟨(\d+),(\d+),(\d+),(true|false)⟩',body)
        assert len(pts)==60
        for g,k in [('A'+s,0),('A'+s+'D',1)]:
            assert sorted(int(p[k]) for p in pts)==sorted(min(max(t-720,0),194)for t in arms[g])
        M=D=0;lefts=0
        for xi,yi,a0,side in pts:
            x=int(xi);y=int(yi);a=int(a0);left=side=='true'
            assert 0<=a<=24 and (not left or (mode=='real' and a>0))
            if mode=='endpoints':assert a in [0,24]
            gap=min(max(a,y),170+a)-min(max(a,x),170+a)
            m=gap if min(x,y)>a-int(left)else 0
            D+=gap;M+=m
            lefts+=left
        assert (M,D)==(int(r['M']),int(r['D']))
        assert lefts==int(name=='FClosure')
        count+=len(pts);ties+=lefts
    assert count==360 and ties==1
    # Extract every TeX row and check the order and group tags.
    lines=raw.splitlines()
    blocks={}
    for idx,line in enumerate(lines):
        tag=re.search(r'\((AFD?|AMD?)\)',line)
        if tag:
            values=[]
            for j,row in enumerate(lines[idx+1:idx+7]):
                cells=[int(z) for z in re.findall(r'\d+',row)]
                assert len(cells)==11 and cells[0]==1+10*j
                values+=cells[1:]
            blocks[tag[1]]=values
    assert blocks==arms


if __name__=='__main__':
    if not __debug__:raise SystemExit('Assertions required')
    counts=read('inputs/ages.csv')
    arms={a:sorted(int(r['day'])for r in counts if r['group']==a for _ in range(int(r['frequency'])))
          for a in ['AF','AFD','AM','AMD']}
    source=(ROOT/'formal/Duration.lean').read_text()
    printed=(ROOT/'inputs.tex').read_text()
    compare(source,printed,arms)
    changed=source.replace('⟨0,194,0,false⟩','⟨1,194,0,false⟩',1)
    assert changed!=source
    for text,tex in [(changed,printed),(source,printed.replace('644','645',1))]:
        try:compare(text,tex,arms)
        except AssertionError:continue
        raise AssertionError('A changed event age was accepted')
    print('PASS all 360 formal slots and 240 printed ages. Two changed inputs rejected.')
