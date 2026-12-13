"""Recheck the first inclusion, then move only if certified. Same window of 8."""
import time,resource,sys,json
from windows import adapt,check,o,start,seed_bound,weights,Q
L,N=8192,8
x=start(L)
e=seed_bound(x,weights(L))
k=Q(1,200)
records=[]
for i in range(1,N+1):
    t=time.perf_counter()
    y,p=o.propose(x,float(k))
    if y is None:raise ArithmeticError(p)
    g=o.assess(x,y,k)
    if g['status']!='numerical':raise ArithmeticError(g)
    a=adapt(x,y,k,8,e)
    a.update(i=i,seconds=time.perf_counter()-t,gate=g,
             peak_MiB=resource.getrusage(resource.RUSAGE_SELF).ru_maxrss / (1024**2 if sys.platform=='darwin' else 1024))
    records.append(a)
    (o.ROOT/'results/large_retry.json').write_text(json.dumps(records,indent=2)+'\n')
    print(i,a['status'],a['reason'],a.get('q'),a.get('out'),a['seconds'],flush=True)
    if a['status']!='certified':break
    x,e=y,a['out']
