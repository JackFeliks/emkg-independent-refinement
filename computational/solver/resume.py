"""Recompute the centers, resume from an already validated prefix, never from failed output."""
from field_boxes import *
from slot_bound import bounds

def run_tail(count,s,factor):
    L=8192
    k=Q(1,200)
    x=start(L)
    w=weights(L)
    old=np.nextafter(np.broadcast_to(w*seed_bound(x,w),x.shape),np.inf)
    path=o.ROOT/'results/field_boxes.json'
    rows=[r for r in json.loads(path.read_text()) if r['L']==L]
    log=dict(source_sha256=o.hashlib.sha256(path.read_bytes()).hexdigest(),prefix=count,
             L=L,N=8,k=str(k),s=s,factor=factor,steps=[])
    dest=o.ROOT/'results'/f'tail{count}_{s}_{factor:g}.json'
    for i in range(1,9):
        tic=time.perf_counter()
        y,p=o.propose(x,float(k))
        if y is None:raise ArithmeticError(p)
        gate=o.assess(x,y,k)
        if gate['status']!='numerical':raise ArithmeticError(gate)
        if i<=count:
            r=rows[i-1]
            if not (r['i']==i and r['status']=='certified' and r['old_hash']==o.digest(old)
                    and r['k']==str(k) and r['input_hash']==o.digest(x)
                    and r['output_hash']==o.digest(y)):raise ArithmeticError('prefix')
            new=np.broadcast_to(np.array(r['radii']),x.shape).copy()
            a=bounds(x,y,old,new,k)
            if o.digest(new)!=r['new_hash'] or not a['pass_slots']:raise ArithmeticError('old')
            a.update(status='prior_certified',input_hash=o.digest(x),output_hash=o.digest(y),
                     old_hash=o.digest(old),new_hash=o.digest(new))
        else:
            new,a=shaped(x,y,k,s,old,factor,3. if s>=12 else 0.)
        a.update(i=i,seconds=time.perf_counter()-tic,gate=gate,
                 peak_MiB=resource.getrusage(resource.RUSAGE_SELF).ru_maxrss / (1024**2 if sys.platform=='darwin' else 1024))
        log['steps'].append(a)
        log.update(accepted=i if new is not None else i-1,status='certified' if i==8 and new is not None else 'undecided')
        dest.write_text(json.dumps(log,indent=2,allow_nan=False)+'\n')
        print(i,a['status'],a.get('reason'),a.get('q'),a.get('out'),a.get('jump_upper'),a['seconds'],flush=True)
        if new is None:break
        x,old=y,new
    if log['status']=='certified':
        np.savez(dest.with_suffix('.npz'),center=x,radius=old)
if __name__=='__main__':run_tail(int(sys.argv[1]),int(sys.argv[2]),float(sys.argv[3]))
