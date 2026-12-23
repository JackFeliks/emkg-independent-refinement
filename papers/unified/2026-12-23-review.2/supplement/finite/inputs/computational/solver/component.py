"""Per-component propagation on exact projected magnetic data."""
import ctypes as ct
import time, json
from fractions import Fraction as Q
import numpy as np
from spatial import dll,o,weights,start,seed_bound,upper,jump_interval

dll.radii.argtypes=[ct.c_int,o.arr,o.arr,o.arr,o.arr,*([ct.c_double]*3),o.arr]

def validate(x,y,w,old,outer,k):
    x,y=o.array(x),o.array(y)
    old=o.array(old)
    w=np.require(w,np.float64,['C','A'])
    if x.shape!=y.shape or x.shape!=old.shape or w.shape!=(22,) or not np.isfinite(w).all() or w.min()<=0:
        raise ValueError('shapes or weights')
    if not (isinstance(k,Q) and k>0 and type(outer)==float and outer>0): raise ValueError('k or outer')
    v=np.empty(3+x.size)
    code=dll.radii(len(x),x,y,w,old,outer,-upper(-k),upper(k),v)
    if code:return None,dict(status='undecided',reason={4:'domain_or_interval',5:'outer_radius',
                                                         6:'iteration_limit'}.get(code,'parameters'))
    q,r,n=map(float,v[:3])
    new=v[3:].reshape(x.shape)
    e=float(np.nextafter(np.max(old/w),np.inf))
    try:fits,jump,alpha=jump_interval(x,y,w,e,r,k)
    except (ValueError,ArithmeticError):return None,dict(status='undecided',reason='guard')
    data=dict(e=e,out=r,alpha=alpha,jump_upper=jump,q=q,sweeps=int(n),old_hash=o.digest(old),
              new_hash=o.digest(new),input_hash=o.digest(x),output_hash=o.digest(y),
              max_component=float(new.max()),max_observation_error=upper(Q(alpha)*Q(r)))
    if not fits:return None,dict(status='undecided',reason='guard',**data)
    return new,dict(status='certified',reason='',**data)

def run(L,N,count=None,verbose=False):
    x=start(L)
    k=Q(1,25*N)
    w=weights(L)
    t0=time.perf_counter()
    e=seed_bound(x,w)
    old=np.nextafter(np.broadcast_to(e*w,x.shape),np.inf)
    rows=[]
    for j in range(count or N):
        t=time.perf_counter()
        y,info=o.propose(x,float(k))
        if y is None: raise ArithmeticError(info)
        check=o.assess(x,y,k)
        if check['status']!='numerical':
            rows.append(dict(L=L,N=N,i=j+1,status=check['status'],reason=check['reason']))
            break
        outer=max(1e-9,10*float(np.max(old/w)))
        new,a=validate(x,y,w,old,outer,k)
        a.update(L=L,N=N,i=j+1,outer=outer,k=str(k),weights=w.tolist(),seconds=time.perf_counter()-t)
        rows.append(a)
        if verbose:print(L,N,j+1,a['status'],a['reason'],a.get('out'),a.get('sweeps'),flush=True)
        if new is None:break
        x,old=y,new
    print('L',L,'N',N,'last',len(rows),a['status'],a['reason'],'out',a.get('out'),'obs',
          a.get('max_observation_error'),'s',time.perf_counter()-t0,flush=True)
    return x,old,rows

if __name__=='__main__':
    data=[]
    for L,N,count in [(8,8,8),(32,16,16),(128,32,32),(128,4,4),(256,4,4),
                      (256,16,16),(512,32,32),(1024,64,1),(2048,64,1)]:
        data.extend(run(L,N,count)[2])
        (o.ROOT/'results/component.json').write_text(json.dumps(data,indent=2)+'\n')
