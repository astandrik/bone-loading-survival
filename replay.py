"""Rebuild the audit in a temporary directory. No downloads or installation.

Python 3.11+ with its standard library suffices for the default checks.
Supply --science with a Python that has NumPy and SciPy for the dense
assignment check and the 100,000 independent resamples per sex. Supply
--source with Data S1 (ZIP or XLSX) and optionally --reader with a Python
that has openpyxl. --r points to Rscript, --lean to the local Lean SDK.
"""
import argparse
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile


ROOT=Path(__file__).resolve().parent
PY=Path(sys.executable)
GROUPS=['cuts','prices','routes','shared','logic','robustness','evidence','power','width','review','compatibility','reference','limits','order','split','duration_dual','coarsening','direction']


def main():
    if not __debug__:raise SystemExit("Use Python with assertions enabled")
    parser=argparse.ArgumentParser(description=__doc__)
    for name in ('science','reader','source','lean','r'):
        parser.add_argument('--'+name,type=lambda x:Path(x).expanduser().absolute())
    args=parser.parse_args()
    if args.reader and not args.source:parser.error('--reader requires --source')
    if args.r and not args.science:parser.error('--r needs --science to regenerate the bootstrap table')
    with tempfile.TemporaryDirectory(prefix='bone-check-')as tmp:
        stage=Path(tmp)
        for name in ('inputs','code','verification','formal'):
            shutil.copytree(ROOT/name,stage/name,ignore=shutil.ignore_patterns('__pycache__','*.pyc'))
        fresh=stage/'results'
        fresh.mkdir()
        env=dict(os.environ,PYTHONDONTWRITEBYTECODE='1',OMP_NUM_THREADS='1',
                 OPENBLAS_NUM_THREADS='1',MKL_NUM_THREADS='1',VECLIB_MAXIMUM_THREADS='1')
        for name in ('PYTHONPATH','PYTHONOPTIMIZE'):
            env.pop(name,None)
        def run(*cmd):
            print('Checking',Path(cmd[2]).name,flush=True)
            p=subprocess.run(cmd,cwd=stage,env=env,text=True,stdout=subprocess.PIPE,stderr=subprocess.STDOUT)
            if p.returncode:
                print(p.stdout)
                raise SystemExit(f'Check failed with code {p.returncode}')
            print('\n'.join(s for s in p.stdout.splitlines() if s.startswith('PASS')))
        if args.source:
            run(PY,'-B','code/source.py',args.source)
            if args.reader:run(args.reader,'-B','verification/verify_workbook.py',args.source)
        shutil.copyfile(ROOT/'inputs.tex',stage/'inputs.tex')
        for name in GROUPS:
            run(PY,'-B','code/'+name+'.py')
        run(PY,'-B','verification/small.py')
        run(PY,'-B','verification/projections.py')
        run(PY,'-B','verification/boundaries.py')
        for name in ('order','split','duration'):
            run(PY,'-B','verification/'+name+'_check.py')
        run(PY,'-B','verification/power_check.py')
        run(PY,'-B','verification/limits_check.py')
        run(args.science or PY,'-B','verification/compatibility_check.py',*(['--dense']if args.science else []))
        for name in ('anchor.csv','anchor_certificate.csv'):
            shutil.copyfile(ROOT/'results'/name,fresh/name)
        run(PY,'-B','verification/anchor_check.py','--new')
        if args.science:
            run(args.science,'-B','verification/review_check.py','--dense')
            run(args.science,'-B','verification/width_check.py','--dense')
            run(args.science,'-B','code/calendar_budget.py','--check')
            run(args.science,'-B','code/bootstrap.py')
            run(args.science,'-B','verification/direct.py')
            run(args.science,'-B','verification/coarsening_check.py')
            run(args.science,'-B','verification/direction_check.py')
        else:
            run(PY,'-B','verification/width_check.py')
            run(PY,'-B','verification/review_check.py')
        expected={p.name for p in (ROOT/'results').glob('*.csv')}
        if not args.science:expected.remove('bootstrap.csv')
        actual={p.name for p in fresh.glob('*.csv')}
        if expected!=actual:raise SystemExit(f'Different files {expected^actual}')
        for name in sorted(expected):
            if (ROOT/'results'/name).read_bytes()!=(fresh/name).read_bytes():
                raise SystemExit(f'Reproduction mismatch in {name}')
        if not args.science:
            print('PASS two input timing certificates validated. Bootstrap and solver rerun omitted.')
        print('PASS',len(expected)-2,'regenerated tables match byte for byte')
        if args.r:run(args.r,'--vanilla','verification/independent.R')
        if args.lean:run(PY,'-B','verification/lean.py',args.lean)
    print('Completed requested checks. Temporary working copy released.')


if __name__=='__main__':main()
