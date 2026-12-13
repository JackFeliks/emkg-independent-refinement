"""Validate before advancing. Exact projected magnetic seed or supplied binary64 state."""
import argparse,json,math,time,resource,sys
from pathlib import Path
from fractions import Fraction as Q
import numpy as np
from spatial import o,weights,seed_bound,upper,start
import component,windows,field_boxes

def evolve(L,N,T='0.04',initial=None,limit=0,window=8,fields=False,wide=False,progress=None,unique=False):
    """Return centers, component radii and per-attempt evidence. T is a rational.
    With initial supplied the target seed is exactly that float64 array.
    Otherwise it is the mathematical raised-sine projection.
    """
    T=Q(str(T))
    if not (8<=L<=100000 and N>=1 and type(N)==int and T>0 and
            0<=limit<=16 and 0<=window<=100):raise ValueError('parameters')
    if wide:fields=True
    if fields and not window:raise ValueError('fields requires window')
    x0=start(L) if initial is None else o.array(initial).copy()
    if len(x0)!=L:raise ValueError('L')
    w=weights(L)
    try: bad=o.domain(x0)
    except ArithmeticError: bad='nonfinite'
    if bad:
        return x0,None,dict(status='undecided' if bad=='nonfinite' else 'rejected',
                            reason=bad,attempts=[])
    e0=seed_bound(x0,w) if initial is None else 0.
    init=np.nextafter(np.broadcast_to(w*e0,x0.shape),np.inf) if e0 else np.zeros_like(x0)
    log=dict(L=L,N0=N,T=str(T),fields=fields,window=window,wide=wide,seed='projected' if initial is None else 'binary64',
             initial_hash=o.digest(x0),seed_error=e0,attempts=[])
    for attempt in range(limit+1):
        tic=time.perf_counter()
        x=x0.copy()
        old=init.copy()
        k=T/N
        steps=[]
        done=0
        for i in range(1,N+1):
            y,proposal=o.propose(x,float(k))
            row=dict(i=i,proposal=proposal)
            steps.append(row)
            if y is None:
                status,reason=proposal['status'],proposal['reason']
                break
            gate=o.assess(x,y,k)
            row['gate']=gate
            if gate['status']!='numerical' and gate['reason']!='jump':
                status,reason=gate['status'],gate['reason']
                break
            new=None
            e=float(np.nextafter(np.max(old/w),np.inf))
            if gate['status']=='numerical' and not fields:
                outer=max(1e-9,10*e)
                new,diag=component.validate(x,y,w,old,outer,k)
                row['component']=dict(outer=outer,**diag)
            if gate['status']=='numerical' and fields and window:
                try:
                    if wide and e>1e-4:
                        s=min(max(window,12),(L-5)//2)
                        new,c=field_boxes.shaped(x,y,k,s,old,20.,3.)
                    else:
                        new,c=field_boxes.check(x,y,k,min(window,(L-5)//2),old,max(1e-8,20*e))
                except (ArithmeticError,ValueError,np.linalg.LinAlgError) as err:
                    c=dict(status='undecided',reason=str(err))
                row['fields']=c
            elif new is None and window:
                try:
                    c=windows.adapt(x,y,k,min(window,(L-5)//2),e)
                except (ArithmeticError,ValueError,np.linalg.LinAlgError) as err:
                    c=dict(status='undecided',reason=str(err))
                row['window']=c
                if c['status']=='certified':
                    new=np.nextafter(np.broadcast_to(w*c['out'],x.shape),np.inf)
            if gate['status']!='numerical':
                status,reason='rejected','jump'
                break
            if new is None:
                status,reason='undecided','no_inclusion_or_jump_margin'
                break
            if unique:
                from isolate import narrow
                test=narrow(x,old,k)
                row['isolation']=test
                if test['status']!='at_most_one':
                    status,reason='undecided','uniqueness'
                    break
            x,old=y,new
            done=i
            if progress is not None:
                progress(N,i,time.perf_counter()-tic,float(old.max()))
        else:
            status,reason='certified',''
        log['attempts'].append(dict(N=N,k=str(k),steps=steps,accepted=done,status=status,
                                    reason=reason,seconds=time.perf_counter()-tic,
                                    initial_hash=o.digest(x0),state_hash=o.digest(x)))
        if done==N or attempt==limit:break
        N*=2
    log.update(status=status,reason=reason,N=N,accepted=done,
               max_component_radius=float(old.max()),time_reached=str(k*done))
    if limit and status!='certified':
        log.update(status='undecided',reason='retry_budget')
    log['peak_MiB']=resource.getrusage(resource.RUSAGE_SELF).ru_maxrss / (1024**2 if sys.platform=='darwin' else 1024)
    if unique:log['unique_in_sector']=log['status']=='certified'
    return x,old,log

if __name__=='__main__':
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('L',type=int)
    p.add_argument('N',type=int)
    p.add_argument('--unique',action='store_true',help='require exclusion of every other accepted root in this sector')
    p.add_argument('--wide',action='store_true',help='field boxes, widen to radius >=12 when weighted uncertainty exceeds 1e-4 if grid permits')
    p.add_argument('--progress',action='store_true',help='progress on stderr')
    p.add_argument('--fields',action='store_true',help='use 22 radii with the window inverse')
    p.add_argument('--T',default='0.04')
    p.add_argument('--limit',type=int,default=0)
    p.add_argument('--window',type=int,default=8)
    p.add_argument('--input',type=Path)
    p.add_argument('--out',type=Path,help='new npz, only for a complete certified path')
    a=p.parse_args()
    state,bound,log=evolve(a.L,a.N,a.T,None if not a.input else np.load(a.input,allow_pickle=False),
                           a.limit,a.window,a.fields,a.wide,
                           (lambda *v: print(*v,file=sys.stderr,flush=True)) if a.progress else None,unique=a.unique)
    print(json.dumps(log,indent=2,allow_nan=False))
    if log['status']!='certified':raise SystemExit(2)
    if a.out:
        with a.out.open('xb') as f:np.savez(f,center=state,radius=bound)
