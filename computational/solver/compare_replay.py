"""Same-machine, deterministic fields only. Elapsed time and high water marks vary."""
from pathlib import Path
import csv,json,sys,hashlib,numpy as np
main=Path(sys.argv[1])
here=Path(__file__).resolve().parent/'results'
def normalize(o):
    if isinstance(o,list):return [normalize(v) for v in o]
    if isinstance(o,dict):
        return {k:normalize(v) for k,v in o.items() if not k.endswith(('seconds','MiB'))}
    return o
def read(p):
    if p.suffix=='.csv':
        with p.open() as f:return normalize(list(csv.DictReader(f)))
    v=json.loads(p.read_bytes())
    if p.name.startswith('tail'):
        expected=hashlib.sha256((p.parent/'field_boxes.json').read_bytes()).hexdigest()
        if v.pop('source_sha256')!=expected:raise ValueError('prefix digest')
        for r in v['steps']:r.setdefault('floor',0.)
    return normalize(v)
for p in sorted(main.iterdir()):
    if p.suffix not in ('.csv','.json','.npz'):continue
    q=here/p.name
    if p.suffix=='.npz':
        with np.load(p) as a,np.load(q) as b:
            if set(a)!=set(b) or any(not np.array_equal(a[k],b[k]) for k in a):raise ValueError(p)
    elif read(p)!=read(q):raise ValueError(p)
    print('MATCH',p.name)
