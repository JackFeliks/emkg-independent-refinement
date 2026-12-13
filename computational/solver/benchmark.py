"""Fresh solver processes. Independent reference is opened only after run() returns."""
import os,sys,resource,subprocess,csv,json
from pathlib import Path
import online as o
from experiment import start,obs,sample,rms,constraints,ten
from evolve import CASES
import numpy as np
from fractions import Fraction as Q
D=o.ROOT/'results'
fresh=o.BASE/'base'
T=Q(1,25)
def table(name,rows):
    with (D/(name+'.csv')).open('w',newline='') as f:
        w=csv.DictWriter(f,list(dict.fromkeys(k for r in rows for k in r)),lineterminator='\n')
        w.writeheader()
        w.writerows(rows)

def metrics(y):
    err=y-sample(np.load(fresh/'reference/solution.npy'),len(y))
    # Spatial sup of the same observations as obs (incoming slots included by periodicity).
    p=np.roll(err,-1,0)
    m=np.roll(err,1,0)
    h=2*np.pi/len(y)
    high=max(ten(err[:,:7]).max(),ten(err[:,11:18]).max(),abs(err).max(),
             ten((p[:,:7]-m[:,:7])/(2*h)).max(),
             ten((p[:,:7]+m[:,:7]-2*err[:,:7])/(2*h)).max(),
             np.max(abs(p[:,8:11]-err[:,8:11]))/h)
    c=constraints(y)
    f=dict(obs=obs(err),obs_max=float(high),field_rms=rms(err),field_max=float(abs(err).max()))
    for a,z in zip(['H','M','Mx','My','Mz','G'],[c[:,0],np.linalg.norm(c[:,1:4],axis=1),*c[:,1:].T]):
        f[a+'_rms']=rms(z)
        f[a+'_max']=float(np.max(abs(z)))
    return f

def worker(L,n,mode):
    seed=start(L)
    r=o.run(seed,n,mode,record=True)
    mem=lambda how: resource.getrusage(how).ru_maxrss / (1024**2 if sys.platform=='darwin' else 1024)
    rss=mem(resource.RUSAGE_SELF)
    child=mem(resource.RUSAGE_CHILDREN)
    a=r['attempts']
    N=r['N']
    if mode in ('baseline','double'):
        for i,s in enumerate(r['log']):
            s['delta_residual']=float(s.pop('residual'))
            s['N']=N
            s.update(o.assess(r['path'][i],r['path'][i+1],T/N))
    for j in a:
        if j['initial']!=o.digest(seed):raise ValueError('restart')
    path=fresh/'states'/f'L{L}_N{N}.npy'
    if path.exists():
        orig=np.load(path,mmap_mode='r')
        if not np.array_equal(r['path'],orig[:r['steps']+1]): raise ValueError('state drift')
    meta=dict(L=L,initial_N=n,mode=mode)
    row=dict(**meta,N=N,steps=r['steps'],status=r['status'],reason=r['reason'],
             seconds=sum(j['seconds'] for j in a),retry_seconds=sum(j['seconds'] for j in a[:-1]),
             attempts=len(a),cpu_process_MiB=rss,solver_child_MiB=child,
             peak_MiB=max(rss,child),input_sha=o.digest(seed),state_sha=o.digest(r['state']))
    for name in ['iterations','factors','delta_residual','pair_residual','pair_rms','ratio']:
        v=[float(s[name]) for s in r['log'] if name in s]
        if v:row[name]=(sum if name in ('iterations','factors') else max)(v)
    if r['steps']==N:
        row.update(metrics(r['state']))
        row['final_run_ratio']=max(s['ratio'] for s in r['log'] if s['N']==N)
    print(json.dumps([row,[dict(**meta,**j) for j in a],[dict(**meta,**j) for j in r['log']]],allow_nan=False))

def suite():
    rows,attempts,steps=[],[],[]
    focus=[(32,1),(128,1),(256,1),(512,1),(512,2),(2048,2),(8192,1),(8192,2),(8192,4)]
    def trial(L,n,mode):
        args=[sys.executable,'-B',__file__,str(L),str(n),mode]
        row,a,s=json.loads(subprocess.check_output(args))
        rows.append(row)
        attempts.extend(a)
        steps.extend(s)
        print(L,n,mode,row['status'],row['N'],round(row['seconds'],3),flush=True)
        for tag,data in [('runs',rows),('attempts',attempts),('steps',steps)]:table(tag,data)
        return row
    for L,n in focus+[v for v in CASES if v not in focus]:
        b=trial(L,n,'baseline')
        s=trial(L,n,'stop')
        if (L,n) in focus or s['status']!='numerical':
            d=trial(L,n,'double')
            r=trial(L,n,'retry')
            if r['status']=='numerical':
                final=r['N']
                # This comparator is retrospective, used only to isolate retry overhead.
                if final not in (n,2*n):
                    direct=trial(L,final,'baseline')
                else:direct=d if final==2*n else b
                if r['state_sha']!=direct['state_sha']: raise ValueError('restart drift')
    old={(int(r['L']),int(r['N']),int(r['step'])):r for r in csv.DictReader(
        (o.ROOT.parent/'EMKG-branch/numerics/steps.csv').open())}
    base={(s['L'],s['N'],int(s['step'])):s for s in steps if s['mode']=='baseline'}
    if set(base)!=set(old):raise ValueError('matrix')
    for key,s in base.items():
        if s['guard']!=old[key]['result'] or any(s[name]!=float(old[key][name]) for name in o.guard.LABELS):
            raise ValueError(key)
    print('PASS all seven slot maxima and exact jump decisions for 1017 new pairs')
    print('pair failures',sum(s['pair_residual']>s['tolerance'] for s in base.values()))
if __name__=='__main__':
    if len(sys.argv)>1: worker(int(sys.argv[1]),int(sys.argv[2]),sys.argv[3])
    else: suite()
