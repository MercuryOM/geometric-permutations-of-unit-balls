"""Clean local build, axiom audit and kernel replay. Run python -B audit.py."""
if not __debug__: raise RuntimeError('Disable Python optimization')
import sys, pathlib, subprocess as sp, json, hashlib, time, re, os
sys.dont_write_bytecode=True
sys.argv.append('--clean')
import build
from concurrent.futures import ThreadPoolExecutor
out=build.out
print('clean',out,flush=True)
groups='Base,Check Distance,Boxes,TreeII TreeI,Second First Formula Angles Support Critical Motion Shrink,Triple MainFour Order Enumerate Local Global Example Result Semantics'.split()
modules=[m for g in groups for m in g.split(',')]
assert set(modules)=={x.stem for x in build.root.glob('*.lean')}
def sha(path):
 return hashlib.sha256(path.read_bytes()).hexdigest()
def hashes():
 return {n:sha(pathlib.Path(n)) for n in sorted([m+'.lean' for m in modules]+['build.py','generate.py','audit.py','lean-toolchain'])}
start=time.monotonic()
src=hashes()
with ThreadPoolExecutor(3) as pool:
 for g in groups:
  if not all(list(pool.map(build.build,g.split(',')))):sys.exit(1)
assert src==hashes()
checked={}
for m in modules:
 s=(out/(m+'.log')).read_text(encoding='utf8')
 for name,ax in re.findall(r"'([^']+)' depends on axioms: \[([^\]]+)\]",s):
  assert set(ax.split(', ')) <= {'propext','Classical.choice','Quot.sound'}
  checked[name]=ax
targets=['four_balls','conjecture_one','maximum_two','attained','dimension_one','attained_one','parametrize','exact_order','trans_iff','equiv_iff','separated_iff','Axis.before_iff']
names=['FourBalls.'+x for x in targets]
assert all(x in checked for x in names)
report=dict(lean=sp.check_output([str(build.bin/'lean.exe'),'--version'],env=build.env).decode().strip(),sourceSHA256=src,axioms=checked,modules=modules,seconds=round(time.monotonic()-start,2))
def save():
 (out/'audit.json').write_text(json.dumps(report,indent=2),encoding='utf8')
save()
print("CLEAN OK",len(modules),len(checked),flush=True)
export=out/'proof.jsonl'
with export.open('wb') as f,(out/'export.log').open('wb') as err:
 sp.run([str(build.bin/'leanexport.exe'),'Semantics','--',*names],env=build.env,stdout=f,stderr=err,check=True)
print("export",export.stat().st_size,flush=True)
with (out/'replay.log').open('wb') as log:
 sp.run([str(build.bin/'leanchecker.exe'),'--silent','--from-export',str(export)],env=build.env,stdout=log,stderr=sp.STDOUT,check=True)
report.update(replay='leanchecker --silent --from-export',targets=names,exportBytes=export.stat().st_size,totalSeconds=round(time.monotonic()-start,2))
save()
print("REPLAY OK",flush=True)
export.unlink()
