"""Run from this directory. With --emit, create a new exact certificate."""
import hashlib
import json
from pathlib import Path
import sys
from folds import *
from identities import identities

if not __debug__:
    raise RuntimeError("Run without -O. Exact comparisons are assertions.")
if sys.argv[1:] not in ([],['--emit']):
    raise SystemExit("use verify.py [--emit]")

def controls():
    f=[-3,1,1]
    g=[-2,3]
    assert resultant(f,g)==-17
    for m in range(1,4):
        for n in range(1,4):
            f=[(-1)**i*(i+3) for i in range(m+1)]
            g=[(i*i+2) for i in range(n+1)]
            assert sylvester_resultant(f,g)==resultant(f,g)
    # (-3,1/2,1/2,5) contains a repeated real root.
    poly=[1]
    for v,w in [(3,1),(-1,2),(-1,2),(-5,1)]:
        poly=[v*x+w*y for x,y in zip(poly+[0],[0]+poly)]
    S=Sturm(poly)
    assert S.gcd_degree==1 and S.count('-inf','+inf')==3
    assert S.count(0,1)==1 and resultant(poly,derivative(poly))==0
    print('resultant determinant and repeated-root controls passed')

controls()
P,data,hi,borders=derive()
identities(data)
check_grid(P)
cert={'P_k_z_c':sorted([i,j,c] for (i,j),c in P.c.items()),
      'parameter':{},'folds':[],'samples':{}}
D=allchecks(P,hi,borders,cert['parameter'])
folds(P,data,D,cert['folds'])
samples(P,data,cert['samples'])
payload=(json.dumps(cert,sort_keys=True,indent=2)+'\n').encode()
path=Path(__file__).with_name('certificate.json')
if sys.argv[1:]:
    with path.open('xb') as f: f.write(payload)
else:
    assert payload==path.read_bytes(), 'certificate differs'
print('PASS sha256',hashlib.sha256(payload).hexdigest())

