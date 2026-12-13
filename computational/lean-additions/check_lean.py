from pathlib import Path
import subprocess as sp
import os
os.chdir(Path(__file__).resolve().parent)
def run(f):
    return sp.run(['bash','lean.sh',str(f)],stdout=sp.PIPE,stderr=sp.STDOUT,text=True)
p=Path('Validation.lean')
res=run(p)
print(res.stdout)
if res.returncode or res.stdout.count('depends on axioms')!=7 or 'sorry' in res.stdout:raise RuntimeError('Lean')
Path('evidence/lean.log').write_text(res.stdout)
for name,a,b in [('budget','+ A + B ≤ budget','+ A ≤ budget'),
                 ('input','d + b * e + q * r ≤ r','d + q * r ≤ r'),
                 ('energy','+ k i*D*M i)/(c-k i*D)','+ 0)/(c-k i*D)')]:
    s=p.read_text()
    if s.count(a)!=1:raise RuntimeError(a)
    f=Path('build/Negative.lean')
    f.write_text(s.replace(a,b))
    test=run(f)
    if not test.returncode or 'linarith' not in test.stdout or 'unknownIdentifier' in test.stdout:
        raise RuntimeError(test.stdout[:1000])
    print(name,'rejected:',next(line for line in test.stdout.splitlines() if 'error:' in line))
