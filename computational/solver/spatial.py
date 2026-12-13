"""Interval validation of the 22-component x-dependent lattice equations."""
import math, ctypes as ct, time, json
from fractions import Fraction as Q
import numpy as np
from rigorous import I,pt,S
import online as o
from experiment import start

dll=ct.CDLL(str(o.BASE/'interval.so'))
dll.bounds.argtypes=[ct.c_int,o.arr,o.arr,o.arr,*([ct.c_double]*4),o.arr]
lo,hi=o.PI
if not (Q(float.fromhex('0x1.921fb54442d18p+2'))<=2*lo<=2*hi<=Q(float.fromhex('0x1.921fb54442d19p+2'))
        and Q(4**33,math.factorial(33))<Q(1.e-17)):
    raise ArithmeticError('Taylor or pi constant')

def upper(v):
    x=float(v)
    return math.nextafter(x,math.inf) if Q(x)<v else x

def trig(a,odd):
    if a.mag()>7*S: raise ValueError('Taylor domain')
    p=pt(1)
    for j in range(72-odd,1,-2):p=1-a**2*p/(j*(j-1))
    rad=pt(Q(7**73,math.factorial(73))).u
    return (a*p if odd else p)+I(-rad,rad)

def seed_bound(x,w):
    """Enclose the analytically projected raised-sine seed, including edge sampling."""
    L=len(x)
    h=I(pt(2*lo/L).l,pt(2*hi/L).u)
    E=[1+trig((pt(i)+Q(1,2))*h,1) for i in range(L)]
    error=0
    for i,z in enumerate(x):
        B=1+trig(i*h,1)
        C=trig(i*h,0)
        pxy=-B**2/2
        rho=(5*B**2+2+5*C**2/4)/2
        pyy=pt(Q(1,4))+rho/2+pxy**2
        exact=[1,1,1,0,1,0,0,0,B,1,0,1,pyy,pyy,pxy,0,0,0,E[i],0,1,-(E[i]-E[i-1])/(2*h)]
        error=max(error,max(((pt(a)-pt(float(b)))/float(c)).mag() for a,b,c in zip(exact,z,w)))
    return upper(Q(error,S))

def jump_interval(x,y,w,e,r,k):
    L=len(x)
    h=I(pt(2*lo/L).l,pt(2*hi/L).u)
    sq=o.guard.maxima(*([tuple(map(o.guard.scaled,row)) for row in z.tolist()] for z in (x,y)))
    m=max((pt(v).sqrt()/h if j in (2,3,5,6) else pt(v).sqrt()).u for j,v in enumerate(sq))
    X=sum(pt(float(c))**2 for c in w[:7])+pt(float(w[3]))**2
    P=sum(pt(float(c))**2 for c in w[11:18])+pt(float(w[14]))**2
    alpha=max(X.sqrt().u,P.sqrt().u,(2*X.sqrt()/h).u,
              pt(float(max(w))).u,(2*pt(float(max(w[8:11])))/h).u)
    jump=I(0,m)+I(0,alpha)*(pt(e)+pt(r))
    budget=(h.sqrt()+pt(k)).sqrt()
    return jump.u<=budget.l,upper(Q(jump.u,S)),upper(Q(alpha,S))

def validate(x,y,w,e,r,k):
    x,y=o.array(x),o.array(y)
    w=np.require(w,np.float64,['C','A'])
    if x.shape!=y.shape or w.shape!=(22,) or not (np.isfinite(w).all() and w.min()>0):
        raise ValueError('shapes or weights')
    if not (isinstance(k,Q) and k>0 and type(e)==float and type(r)==float and 0<=e and r>0):
        raise ValueError('rational time step and float radii required')
    v=np.empty(3+2*x.size)
    code=dll.bounds(len(x),x,y,w,e,r,-upper(-k),upper(k),v)
    if code: return dict(status='undecided',reason='domain_or_interval_'+str(code))
    d,q,raw=map(float,v[:3])
    data=dict(e=e,r=r,k=str(k),d=d,q=q,q_unweighted=raw,
              input_hash=o.digest(x),output_hash=o.digest(y),weights=w.tolist())
    if not q<1: return dict(status='undecided',reason='contraction',**data)
    radius=upper((Q(d)+(1+Q(q))*Q(e))/(1-Q(q)))
    if radius>r:return dict(status='undecided',reason='inclusion',needed=radius,**data)
    try:fits,jump,alpha=jump_interval(x,y,w,e,radius,k)
    except (ValueError,ArithmeticError):return dict(status='undecided',reason='guard',**data)
    return dict(status='certified' if fits else 'undecided',reason='' if fits else 'guard',
                out=radius,jump_upper=jump,alpha=alpha,**data)

def weights(L):
    return np.array([min(.08,2*math.pi/L)]*11+[1.]*11)

def trial(L,N,steps,kind):
    w=weights(L)
    x=start(L)
    k=Q(1,25*N)
    e=seed_bound(x,w)
    rows=[]
    for j in range(steps):
        t=time.perf_counter()
        y,info=o.propose(x,float(k))
        if y is None: raise ValueError(info)
        check=o.assess(x,y,k)
        if check['status']!='numerical':
            print('gate',L,N,j+1,check['reason'])
        r=max(1e-10,5*e)
        a=validate(x,y,w,e,r,k)
        a.update(L=L,N=N,i=j+1,series=kind,seconds=time.perf_counter()-t,numerical=check['status'])
        print(kind,L,N,j+1,a['status'],a['reason'],'q',a.get('q'),'raw',a.get('q_unweighted'),'e',a.get('out'))
        rows.append(a)
        if a['status']!='certified':break
        x,e=y,a['out']
    return rows

if __name__=='__main__':
    rows=[]
    for L,N in [(8,8),(16,16),(32,32),(64,64),(128,128),(256,256),(512,512)]:
        rows+=trial(L,N,1,'coupled')
    for L in (8,16,32,64,128,256):
        rows+=trial(L,4,1,'fixed')
    for L,N in [(8,8),(32,16),(128,32)]:
        rows+=trial(L,N,N,'chain')
    (o.ROOT/'results/spatial.json').write_text(json.dumps(rows,indent=2)+'\n')
