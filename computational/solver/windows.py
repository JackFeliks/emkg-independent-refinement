"""Generate local inverses as guesses. Rigor comes from checking their global defect."""
import numpy as np
from fractions import Fraction as Q
import ctypes as ct
import json,time
from spatial import dll,o,weights,start,seed_bound,upper,jump_interval,pt,I,S,lo,hi
o.lib.blocks.argtypes=[ct.c_int,o.arr,o.arr]
dll.precondition.argtypes=[ct.c_int,ct.c_int,o.arr,o.arr,*([ct.c_double]*4),o.arr,o.arr,o.arr]

def approximate(x,y,k,s):
    L=len(x)
    if not 0<=s<=100 or 2*s+5>L:raise ValueError('window')
    J=np.empty((L,5,22,22))
    if o.lib.blocks(L,.5*(x+y),J):raise ValueError('Jacobian')
    J*=-.5*float(k)
    J[:,2]+=np.eye(22)
    n=2*s+1
    A=np.empty((L,22,22*n))
    b=np.zeros((22*n,22))
    b[22*s:22*s+22]=np.eye(22)
    rows,cols=np.where(np.abs(np.subtract.outer(np.arange(n),np.arange(n)))<=2)
    B=np.zeros((n,22,n,22))
    for i in range(L):
        B[rows,:,cols,:]=J[(rows+i-s)%L,cols-rows+2]
        A[i]=np.linalg.solve(B.reshape(22*n,22*n).T,b).T
    return A

def check(x,y,k,s,e,r,weighted=False):
    x,y=o.array(x),o.array(y)
    if x.shape!=y.shape or not (isinstance(k,Q) and k>0 and type(e)==float and type(r)==float):
        raise ValueError('shape or parameters')
    L=len(x)
    w=weights(L) if weighted else np.ones(22)
    A=approximate(x,y,k,s)
    v=np.empty(3)
    err=dll.precondition(L,s,x,y,e,r,-upper(-k),upper(k),A,w,v)
    if err:return dict(status='undecided',reason='interval_'+str(err))
    q,b,d=map(float,v)
    meta=dict(e=e,r=r,k=str(k),s=s,q=q,weighted=weighted,b=b,d=d,input_hash=o.digest(x),output_hash=o.digest(y),
              A_hash=o.digest(A))
    if q>=1:return dict(status='undecided',reason='contraction',**meta)
    radius=upper((Q(d)+Q(b)*Q(e))/(1-Q(q)))
    if radius>r:return dict(status='undecided',reason='inclusion',needed=radius,**meta)
    fits,jump,alpha=jump_interval(x,y,w,e,radius,k)
    # A direct gravity X slot is also a lower bound. No floating display values.
    sq=o.guard.maxima(*([tuple(map(o.guard.scaled,row)) for row in z.tolist()] for z in (x,y)))
    lower=pt(sq[0]).sqrt()-pt(8).sqrt()*pt(float(w[0]))*(pt(e)+pt(radius))
    budget=(pt(2*hi/L).sqrt()+pt(k)).sqrt()
    outside=lower.l>budget.u
    status='certified' if fits else ('certified_root_outside_jump' if outside else 'undecided')
    return dict(status=status,reason='' if fits or outside else 'jump',out=radius,
                jump_upper=jump,jump_lower=-upper(Q(-lower.l,S)),alpha=alpha,**meta)

def run(L,N,s,steps,weighted=False):
    x=start(L)
    k=Q(1,25*N)
    e=seed_bound(x,weights(L) if weighted else np.ones(22))
    rows=[]
    for i in range(steps):
        t=time.perf_counter()
        y,info=o.propose(x,float(k))
        if y is None:raise ArithmeticError(info)
        gate=o.assess(x,y,k)
        a=check(x,y,k,s,e,max(1e-9,(30 if weighted else 300)*e),weighted)
        a.update(L=L,N=N,i=i+1,gate=gate['status'],ratio=gate['ratio'],seconds=time.perf_counter()-t)
        print(L,N,s,i+1,a['status'],a['reason'],'q',a.get('q'),'out',a.get('out'),'s',a['seconds'],flush=True)
        rows.append(a)
        if a['status']!='certified' or gate['status']!='numerical':break
        x,e=y,a['out']
    return rows

if __name__=='__main__':
    data=[]
    for args in [(256,4,6,4,True),(512,4,8,4,True),(128,1,1,1),(128,1,8,1),(256,4,6,4),(512,4,8,1),(128,2,6,2)]:
        data.extend(run(*args))
        (o.ROOT/'results/windows.json').write_text(json.dumps(data,indent=2)+'\n')

def adapt(x,y,k,s,e):
    """Retry inclusion once on a larger revalidated box, never extrapolate q."""
    r=max(1e-9,30*e)
    a=check(x,y,k,s,e,r,True)
    if a['reason']=='inclusion' and a['needed']<=1e-6:
        b=check(x,y,k,s,e,2*a['needed'],True)
        b['smaller_box']=a
        return b
    return a
