"""Finite precision selection, x-dependent z-even EMKG sector. No reference data."""
from pathlib import Path
import math, sys, ctypes as ct, time, hashlib
from fractions import Fraction as Q
import numpy as np

ROOT=Path(__file__).resolve().parent
BASE=ROOT/'build'
SOURCE=ROOT.parent/'EMKG-independent-test'
sys.path[:0]=[str(SOURCE),str(ROOT.parent/'EMKG-branch/numerics')]
import experiment, guard

lib=ct.CDLL(str(BASE/'bridge.so'))
arr=np.ctypeslib.ndpointer(dtype=np.float64,flags=('C_CONTIGUOUS','ALIGNED'))
lib.proposal.argtypes=[ct.c_int,arr,ct.c_double,ct.c_int,arr,arr]
lib.evaluate.argtypes=[ct.c_int,arr,arr]
PI=guard.pi_interval()
LABELS=['iterations','factors','delta_residual','tolerance','last_correction','mid_H']

def array(x):
    a=np.require(x,dtype=np.float64,requirements=['C','A'])
    if a.ndim!=2 or a.shape[1]!=22 or not 8<=len(a)<=800000:
        raise ValueError('expected (L,22), 8 <= L <= 800000')
    return a

def domain(x):
    if not np.isfinite(x).all():
        raise FloatingPointError('nonfinite')
    a,b,c,d,n,u,v=x.T[:7]
    minor=a*b-d*d
    margin=n*n-(a*u*u+2*d*u*v+b*v*v)
    if not np.isfinite([minor,margin]).all():
        raise FloatingPointError('domain overflow')
    if min(a.min(),minor.min(),c.min())<=0: return 'metric'
    if n.min()<=0: return 'lapse'
    if margin.min()<=0: return 'timelike'
    return ''

def propose(x,k,cap=18):
    x=array(x)
    if not 0<=cap<=1000 or not math.isfinite(k) or k<=0: raise ValueError('cap or k')
    if domain(x): raise ValueError('invalid input')
    y=np.empty_like(x)
    data=np.zeros(6)
    code=lib.proposal(len(x),x,float(k),cap,y,data)
    stats=dict(zip(LABELS,data.tolist()))
    if code:
        stats.update(status='nonconvergence' if code in (1,2) else 'undecided',
                     reason={1:'iteration_cap',2:'Newton_domain_or_linear_solve',3:'internal'}[code])
        return None,stats
    return y,stats

def jump(x,y,k):
    # The original integer guard operates on dyadics, including tensor weights.
    L=len(x)
    tables=([tuple(map(guard.scaled,row)) for row in z.tolist()] for z in (x,y))
    sq=guard.maxima(*tables)
    tag=guard.classify(sq,2*PI[0]/L,2*PI[1]/L,k)
    h=2*math.pi/L
    vals=[math.sqrt(float(v))/(h if i in (2,3,5,6) else 1) for i,v in enumerate(sq)]
    top=max(vals)
    return dict(guard=tag,jump=top,ratio=top/math.sqrt(math.sqrt(h)+float(k)),
                dominant=guard.LABELS[vals.index(top)],**dict(zip(guard.LABELS,vals)))

def assess(x,y,k):
    x,y=array(x),array(y)
    k=Q(str(k))
    if x.shape!=y.shape or k<=0 or not 0<float(k)<math.inf: raise ValueError('pair or k')
    with np.errstate(over='raise',invalid='raise',divide='raise'):
        try:
            mid=x*0.5+y*0.5
            for name,z in [('x',x),('y',y),('mid',mid)]:
                bad=domain(z)
                if bad: return dict(status='rejected',reason=name+'_'+bad)
            f=np.empty_like(mid)
            if lib.evaluate(len(x),mid,f):raise ArithmeticError('field evaluation')
            res=(y-x)-float(k)*f
            h=2*math.pi/len(x)
            tol=3e-14+8*np.finfo(float).eps*(1+float(k)/(h*h))
            report=dict(pair_residual=float(abs(res).max()),pair_rms=experiment.rms(res),
                        tolerance=float(tol),**jump(x,y,k))
            if not np.isfinite([tol,report['pair_residual'],report['ratio']]).all():
                raise ArithmeticError('unresolved floating arithmetic')
            reason='pair_residual' if report['pair_residual']>tol else (
                'jump' if report['guard']=='above' else '')
            return dict(status='rejected' if reason else 'numerical',reason=reason,**report)
        except (ArithmeticError,ValueError) as err:
            return dict(status='undecided',reason=str(err))

def digest(x):
    return hashlib.sha256(x.tobytes()).hexdigest()

def run(initial,N,mode='stop',T='0.04',limit=4,cap=18,record=False):
    """Retry from the same binary64 input. Only the last attempt's prefix is returned.
    baseline and double use the original executable, with no added gate.
    """
    if mode not in ('baseline','double','stop','retry'): raise ValueError('mode')
    T=Q(str(T))
    if type(N)!=int or N<1 or T<=0 or not 0<=limit<=30: raise ValueError('parameters')
    seed=array(initial).copy()
    try: bad=domain(seed)
    except ArithmeticError: bad='nonfinite'
    if bad:
        return dict(state=seed,steps=0,N=N,status='undecided' if bad=='nonfinite' else 'rejected',
                    reason='x_'+bad,attempts=[],log=[],path=[])
    if mode=='double': N*=2
    if mode in ('baseline','double'):
        t=time.perf_counter()
        try:
            _,z,log=experiment.simulate(BASE/'solver',seed,N,T=float(T))
        except RuntimeError as err:
            return dict(state=seed,steps=0,N=N,status='nonconvergence',reason=str(err),
                        attempts=[],log=[],path=[])
        tm=time.perf_counter()-t
        attempt=dict(N=N,steps=N,status='unfiltered',reason='',seconds=tm,initial=digest(seed))
        return dict(state=z[-1].copy(),steps=N,N=N,status='unfiltered',reason='',
                    attempts=[attempt],log=log,path=z if record else [])
    log,attempts=[],[]
    for attempt in range(1+(limit if mode=='retry' else 0)):
        t=time.perf_counter()
        k=T/N
        x=seed.copy()
        path=[x] if record else []
        count=0
        for i in range(1,N+1):
            y,stats=propose(x,float(k),cap)
            if y is not None: stats.update(assess(x,y,k))
            log.append(dict(N=N,step=i,**stats))
            status,reason=stats['status'],stats['reason']
            if status!='numerical': break
            x=y
            count+=1
            if record: path.append(x)
        attempts.append(dict(N=N,steps=count,status=status,reason=reason,
                             seconds=time.perf_counter()-t,initial=digest(seed)))
        if count==N or mode!='retry' or status=='undecided': break
        if attempt==limit:
            status,reason='undecided','retry_budget'
            break
        N*=2
    return dict(state=x,steps=count,N=N,status=status,reason=reason,log=log,
                attempts=attempts,path=path)

if __name__=='__main__':
    import argparse,json
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('mode',choices=['baseline','double','stop','retry'])
    p.add_argument('L',type=int)
    p.add_argument('N',type=int)
    p.add_argument('--T',default='0.04')
    p.add_argument('--input',type=Path)
    p.add_argument('--out',type=Path)
    p.add_argument('--limit',type=int,default=4)
    a=p.parse_args()
    x=np.load(a.input,allow_pickle=False) if a.input else experiment.start(a.L)
    if len(x)!=a.L: p.error('input grid')
    r=run(x,a.N,a.mode,a.T,a.limit)
    state=r.pop('state')
    r.pop('path')
    print(json.dumps(r,indent=2))
    if r['status'] not in ('numerical','unfiltered'):sys.exit(2)
    if a.out:
        with a.out.open('xb') as f: np.save(f,state)
