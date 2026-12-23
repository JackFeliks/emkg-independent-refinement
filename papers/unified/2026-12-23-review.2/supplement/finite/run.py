"""Fresh computation from the published historical code. No reference record is a solver input."""
from pathlib import Path
import numpy as np,sys,json,ctypes as ct,hashlib,math
from fractions import Fraction as Q
here=Path(__file__).parent.resolve()
sys.path.insert(0,str(here/'computational'/'solver'))
import isolate, component, windows
from spatial import upper,weights,o,start,seed_bound
if not __debug__:raise SystemExit('assertions required')
lib=ct.CDLL(str(here/'check_lib.so'))
I,A,F=ct.c_int,o.arr,ct.c_double
lib.exclude.argtypes=[I,A,A,F,F,F,A,I,I,A]
lib.config.argtypes=[I,A,A,A,F,F,F,A,A,I,A]
lib.integrated.argtypes=[I,A,A,F,F,A,A,A,I,A,A]
lib.tighten.argtypes=[I,A,A,A,I]
o.lib.blocks.argtypes=[I,A,A]
def digest(a):
    return hashlib.sha256(a.tobytes()).hexdigest()
def save(stem,a):
    assert np.isfinite(a).all()
    (here/'data'/(stem+'.bin')).write_bytes(a.astype('<f8').tobytes())
def record(label,out):
    (here/'logs'/(label+'.json')).write_text(json.dumps(out,indent=2,allow_nan=False)+'\n')
def params(L,k):
    return -upper(-k),upper(k),upper(Q(isolate.budget(L,k),isolate.S))
def enclose(x,old,k,sweeps,box=None):
    L=len(x)
    E=np.zeros((L,22,2)) if box is None else box.copy()
    J=np.empty((L,5,22,22,2))
    assert E.shape==(L,22,2)
    assert lib.exclude(L,x,old,*params(L,k),E,int(box is not None),sweeps,J)==0
    for v in [J,E]:assert np.isfinite(v).all() and (v[...,0]<=v[...,1]).all()
    return E,J
def edges(J,lower=False):
    m=np.maximum(0,np.maximum(J[...,0],-J[...,1])) if lower else np.maximum(-J[...,0],J[...,1])
    i,s,r,c=np.nonzero(m)
    return 22*i+r,22*((i+s-2)%len(J))+c,m[i,s,r,c]
def certify_weight(r,c,a,w,scale,lower=False):
    # Exact dyadic rounding on a 2^-80 grid followed by integer dot products.
    ws=list(map(int,w));assert min(ws)>0 and max(ws)<=2**61
    sums=[0]*len(ws)
    for i,j,z in zip(map(int,r),map(int,c),map(float,a),strict=True):
        assert z>=0
        p,q=z.as_integer_ratio()
        b,rem=divmod(p<<80,q)
        sums[i]+=(b+int(bool(rem) and not lower))*ws[j]
    q=[Q(t*scale.numerator,(scale.denominator*w)<<80) for t,w in zip(sums,ws,strict=True)]
    return min(q) if lower else max(q)
def field_bound(J,k):
    r,c,a=edges(J)
    def mul(w):
        p=np.bincount(r,weights=a*w[c%22],minlength=len(J)*22)
        return p.reshape(-1,22).max(axis=0)*float(k/2)
    w=weights(len(J))
    best=np.inf
    for _ in range(120):
        p=mul(w); q=max(p/w)
        if q<best:best=q; v=w/w.max()
        if q<.85:break
        w=w/w.max()+p/p.max()
        w=np.maximum(2.**-34,w/w.max())
    integers=np.maximum(1,np.rint(v*2.**45)).astype('int64')
    hi=certify_weight(r,c,a,np.tile(integers,len(J)),k/2)
    assert hi<1,hi
    return dict(bound=str(hi),upper=upper(hi),weights=list(map(int,integers)),jac=digest(J))
def lower_barrier(x,old,k,E):
    V,J=enclose(x,old,k,0,E)
    assert np.array_equal(V,E)
    r,c,a=edges(J,True)
    u=np.ones(x.size)
    for _ in range(750):
        u+=np.bincount(r,weights=a*u[c],minlength=x.size)*float(k/2)
        u/=max(u)
    ints=np.maximum(1,np.rint(u*2.**58)).astype('int64')
    lo=certify_weight(r,c,a,ints,k/2,True)
    assert lo>Q(1007,1000),lo
    record('absolute-barrier',dict(lower=str(lo),weights=list(map(int,ints)),jac=digest(J)))
    print('BARRIER',float(lo))
    return str(lo)
def restrict(x,old,k,y,box):
    L=len(x); u=(x+y)/2
    P=np.zeros((L,7,7));info=np.zeros((L,7,8));E=box.copy()
    def apply(it):
        assert lib.config(L,x,old,u,*params(L,k),E,P,it,info)==0
    apply(0)
    P[:]=np.linalg.inv(np.identity(7)-float(k/2)*info[:,:,1:])
    assert np.isfinite(P).all()
    apply(24)
    save('local-matrix',P)
    return E
def anchor(x,old,k,y,small,wide):
    n=x.size; L=len(x); assert n==704
    J0=np.empty((L,5,22,22))
    assert o.lib.blocks(L,(x+y)/2,J0)==0
    R=np.eye(n)
    for i in range(L):
        for s in range(-2,3):
            j=(i+s)%L
            R[22*i:22*(i+1),22*j:22*(j+1)]-=J0[i,2+s]*float(k/2)
    M=np.ascontiguousarray(np.linalg.inv(R))
    assert np.isfinite(M).all()
    B=restrict(x,old,k,y,wide)
    outer,_=enclose(x,old,k,10,B)
    J=np.empty((L,5,22,22,2))
    C=np.empty((n,n))
    for label,v in [('A',M),('small',small),('wide',wide),('local',B),('old',old),('x',x),('y',y)]:
        save('anchored-'+label,v)
    pieces=16
    case=dict(pieces=pieces,mode=0,count=10,A=digest(M),initial=digest(outer),small=digest(small),steps=[],passed=False)
    for it in range(5):
        assert not lib.integrated(L,x,old,*params(L,k)[:2],small,outer,M,pieces,C,J)
        assert np.isfinite(C).all() and (C>=0).all() and np.isfinite(J).all() and np.all(J[...,0]<=J[...,1])
        for a,b in [('C',C),('J',J),('Y',outer)]: save(f'anchored-{it}-'+a,b)
        step=dict(it=it,C=digest(C),J=digest(J),box=digest(outer))
        case['steps'].append(step)
        # Numerical search only. The integer test is authoritative.
        u=np.ones(n)
        for _ in range(180):
            p=C@u; q=max(p/u)
            if q==0:break
            u=u+p/q;u/=u.max()
        w=np.maximum(1,np.rint(u*2.**48)).astype('int64')
        r,c=np.nonzero(C);hi=certify_weight(r,c,C[r,c],w,Q(1))
        print('ANCHOR',it,float(hi),flush=True)
        step.update(q=str(hi),upper=upper(hi),passed=hi<1,w=digest(w),integers=list(map(int,w)))
        if hi<1:
            case.update(passed=True);record('anchored',case)
            return dict(bound=str(hi),upper=upper(hi),rounds=it+1,source='anchored.json')
        assert not lib.tighten(n,small,outer,C,10)
        step.update(refined=digest(outer))
    raise ArithmeticError('difference test undecided')
def run(L,N):
    x=start(L);k=Q(1,25*N);w=weights(L)
    e0=seed_bound(x,w)
    old=np.nextafter(np.broadcast_to(w*e0,x.shape),np.inf)
    rows=[]
    for i in range(1,N+1):
        y,p=o.propose(x,float(k))
        assert y is not None
        g=o.assess(x,y,k)
        assert g['status']=='numerical'
        e=float(np.nextafter(np.max(old/w),np.inf))
        new,c=component.validate(x,y,w,old,max(1e-9,10*e),k)
        if new is None:
            assert (L,N,i)==(32,1,1) and c['reason']=='iteration_limit'
            c=windows.adapt(x,y,k,8,e)
            assert c['status']=='certified' and c['out']<1e-11
            new=np.nextafter(np.broadcast_to(w*c['out'],x.shape),np.inf)
        assert c['status']=='certified' and c['q']<1
        E,J=enclose(x,old,k,35 if N==1 else 20)
        if N==1:
            small=np.stack((np.nextafter(y-1e-11,-np.inf),np.nextafter(y+1e-11,np.inf)),axis=-1)
            assert np.max(new)<1e-11
            lo=lower_barrier(x,old,k,small)
            result=anchor(x,old,k,y,small,E);result.update(barrier=lo)
        else:
            result=field_bound(J,k)
        row=dict(i=i,L=L,N=N,k=str(k),X=digest(x),old=digest(old),y=digest(y),new=digest(new),outer=digest(E),local=c,gate=g,exclusion=result)
        rows.append(row)
        print('PASS',L,N,i,round(result['upper'],10),flush=True)
        x,old=y,new
    assert len(rows)==N and N*k==Q(1,25)
    record(f'path-{L}-{N}',dict(L=L,N=N,seed_error=e0,steps=rows))
    return max(r['exclusion']['upper'] for r in rows)
if __name__=='__main__':
    tests=[(32,1),(32,4),(64,4),(128,4),(256,16)]
    results={f'{L}/{N}':run(L,N) for L,N in tests}
    assert len(results)==5 and max(results.values())<1
    print('PASS all 29 steps',results)
    record('paths',results)
