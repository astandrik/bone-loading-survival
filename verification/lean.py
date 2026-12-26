"""Run a local Lean SDK and verify the statements and axiom reports from a clean build."""
from pathlib import Path
from tempfile import TemporaryDirectory
import os,re,subprocess,sys

if len(sys.argv)!=2 or not __debug__:
    raise SystemExit("Give the Lean 4.37.1 installation root, with assertions enabled")
sdk=Path(sys.argv[1]).resolve()
formal=Path(__file__).resolve().parents[1]/'formal'
lean=sdk/'bin/lean'
checker=sdk/'bin/leanchecker'
with TemporaryDirectory() as dst:
    env=dict(os.environ,LEAN_SYSROOT=str(sdk),LEAN_PATH=dst,LEAN_NUM_THREADS='1')
    def check(cmd):
        p=subprocess.run(cmd,cwd=formal,env=env,text=True,capture_output=True)
        text=p.stdout+p.stderr
        print(text,end='')
        assert p.returncode==0 and not re.search('sorryAx|error:|warning:|PANIC',text)
        return text
    assert 'version 4.37.1,' in check([lean,'--version'])
    modules=[
        ('Landmark','Check',{'lower','attain','leastCost','price','aggregate','denom'}),
        ('Budget','CheckBudget',{'price','aggregate','bounds','necessary'}),
        ('Split','CheckSplit',{'singleSplit','blocks','increment','optimalCount'}),
        ('Ordering','CheckOrdering',{'exchange','simultaneous','positiveLayer'}),
        ('Duration','CheckDuration',{'jointPrice','singlePrice','sumPrices','boundFWhole','boundFClosure',
                                     'boundFEnds','boundMWhole','boundMClosure','boundMEnds'}),
        ('Reference','CheckReference',{'femalePrice','malePrice','female','male','required','plans'})
    ]
    for module,contract,expected in modules:
        check([lean,'-j1','-o',Path(dst)/(module+'.olean'),module+'.lean'])
        outcome=check([lean,'-j1',contract+'.lean'])
        seen=set(re.findall("'"+module+r"\.(\w+)' does not depend on any axioms",outcome))
        for key,lst in re.findall("'"+module+r"\.(\w+)' depends on axioms:\s*\[([^\]]+)\]",outcome):
            assert set(x.strip()for x in lst.split(','))<={'propext','Classical.choice','Quot.sound'}
            seen.add(key)
        assert seen==expected,(seen,expected)
        assert 'replaying '+module+' with --fresh' in check([checker,'--fresh','--verbose',module])
        print('PASS',module,len(expected),'axiom inventories, explicit contracts and fresh kernel replay')
