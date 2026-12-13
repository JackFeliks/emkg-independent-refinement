"""One radius per component after sparse preconditioning. Preserve all rows."""
from windows import approximate,dll,ct,o,np,Q,weights,seed_bound,start,time,upper,json,jump_interval
import resource,sys
dll.field_boxes.argtypes=[ct.c_int,ct.c_int,o.arr,o.arr,*([ct.c_double]*3),o.arr,o.arr,o.arr,o.arr]

def check(x,y,k,s,old,outer):
    x,y,old=map(o.array,(x,y,old))
    if not (x.shape==y.shape==old.shape and isinstance(k,Q) and k>0 and
            type(outer)==float and outer>0 and 8<=len(x)<=100000):raise ValueError('parameters')
    w=weights(len(x))
    A=approximate(x,y,k,s)
    v=np.zeros(28)
    e=float(np.nextafter(np.max(old/w),np.inf))
    err=dll.field_boxes(len(x),s,x,y,outer,-upper(-k),upper(k),A,w,v,old)
    data=dict(e=e,outer=outer,k=str(k),s=s,A_hash=o.digest(A),old_hash=o.digest(old),
              input_hash=o.digest(x),output_hash=o.digest(y))
    if err in (0,5,6):
        data.update(scalar_q=v[0],scalar_b=v[1],scalar_d=v[2])
    if err:
        return None,dict(status='undecided',reason={5:'outer_radius',6:'iteration_limit'}.get(err,'interval'),**data)
    q,r,n=map(float,v[3:6])
    new=np.broadcast_to(v[6:],x.shape).copy()
    fits,jump,alpha=jump_interval(x,y,w,e,r,k)
    data.update(q=q,out=r,sweeps=int(n),radii=v[6:].tolist(),new_hash=o.digest(new),
                jump_upper=jump,alpha=alpha,max_observation_error=upper(Q(alpha)*Q(r)))
    if not fits:return None,dict(status='undecided',reason='jump',**data)
    return new,dict(status='certified',reason='',**data)

def run(L,N,s,records,filename):
    x=start(L)
    w=weights(L)
    k=Q(1,25*N)
    old=np.nextafter(np.broadcast_to(w*seed_bound(x,w),x.shape),np.inf)
    for i in range(1,N+1):
        tic=time.perf_counter()
        y,p=o.propose(x,float(k))
        if y is None:raise ArithmeticError(p)
        gate=o.assess(x,y,k)
        if gate['status']!='numerical':raise ArithmeticError(gate)
        e=float(np.nextafter(np.max(old/w),np.inf))
        new,a=check(x,y,k,s,old,max(1e-8,20*e))
        a.update(L=L,N=N,i=i,gate=gate,seconds=time.perf_counter()-tic,
                 peak_MiB=resource.getrusage(resource.RUSAGE_SELF).ru_maxrss / (1024**2 if sys.platform=='darwin' else 1024))
        records.append(a)
        filename.write_text(json.dumps(records,indent=2,allow_nan=False)+'\n')
        print(L,N,i,a['status'],a['reason'],a.get('q'),a.get('out'),a['seconds'],flush=True)
        if new is None:break
        x,old=y,new

if __name__=='__main__':
    data=[]
    for args in [(128,2,8),(512,4,8),(8192,8,8)]:
        run(*args,data,o.ROOT/'results/field_boxes.json')

def shaped(x,y,k,s,old,factor=21.,floor=0.):
    """Retry with outer configuration radii proportional to incoming widths."""
    from slot_bound import bounds
    x,y,old=map(o.array,(x,y,old))
    if not (x.shape==y.shape==old.shape and isinstance(k,Q) and k>0 and
            8<=len(x)<=100000 and factor>0):raise ValueError('parameters')
    w=weights(len(x))
    shape=np.maximum(factor*np.max(old,axis=0),w*max(1e-8,floor*float(np.max(old/w))))
    A=approximate(x,y,k,s)
    v=np.zeros(28)
    err=dll.field_boxes(len(x),s,x,y,1.,-upper(-k),upper(k),A,shape,v,old)
    data=dict(outer_vector=shape.tolist(),factor=factor,floor=floor,k=str(k),s=s,A_hash=o.digest(A),
              old_hash=o.digest(old),input_hash=o.digest(x),output_hash=o.digest(y))
    if err in (0,5,6):
        data.update(scalar_q=v[0],scalar_b=v[1],scalar_d=v[2])
    if err:return None,dict(status='undecided',reason={5:'outer_radius',6:'iteration_limit'}.get(err,'interval'),**data)
    new=np.broadcast_to(v[6:],x.shape).copy()
    a=bounds(x,y,old,new,k)
    data.update(q=float(v[3]),out=float(np.nextafter(np.max(new/w),np.inf)),sweeps=int(v[5]),
                radii=v[6:].tolist(),new_hash=o.digest(new),**a)
    if not a['pass_slots']:return None,dict(status='undecided',reason='jump',**data)
    return new,dict(status='certified',reason='',**data)
