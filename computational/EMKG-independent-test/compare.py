"""Compare the numerical payload with a fresh run on the same platform."""
import hashlib
from pathlib import Path
import sys
import re
source=Path(__file__).resolve().parent
fresh=Path(sys.argv[1]).resolve()

def verify(expected,observed,name):
    if expected!=observed:
        raise ValueError(f'payload differs in {name}')

count=0
for line in (source/'STATES.sha256').read_text().splitlines():
    digest,name=line.split()
    verify(digest,hashlib.sha256((fresh/name).read_bytes()).hexdigest(),name)
    count+=1
print(f'PASS {count} raw trajectory, starting derivative and iteration files match SHA-256')
for folder in ('cubic','diagnostics','reference','results'):
    count=0
    for p in sorted((source/folder).iterdir()):
        if p.suffix not in ('.npy','.npz','.csv','.txt') or p.name=='replay.txt':continue
        rel=p.relative_to(source)
        def read(f):
            v=f.read_bytes()
            if f.name=='bandtest.txt':
                return re.sub(rb' factor_ms=[0-9.]+ solve_ms=[0-9.]+',b'',v)
            return v
        verify(read(p),read(fresh/rel),rel)
        count+=1
    print(f'PASS {folder} {count} outputs agree byte for byte, excluding band solver timings' if folder=='results'
          else f'PASS {folder} {count} outputs agree byte for byte')
print('Same-platform rerun only. Reproducibility does not establish a mathematical error bound.')
