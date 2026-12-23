"""Exact real-root isolation, domain decisions and metric increments."""
from derive import *
from math import isqrt

cases=[
    (Q(1,100),128,3,'LLaSSMMbbcM',[1272930542,23229,341343101,522815828],[2]),
    (Q(1,10),8192,3,'LLaSSMMbbcM',[152343849,267113,28976484,61805419],[2]),
    (Q(3,20),8192,1,'LLaSSMMbbcM',[112282923,440456,17619795,49251792],[]),
    (Q(3,8),128,1,'LLaSSMMcM',[71476691,48396620],[]),
]

def signed_recovery(k,z,data):
    a,c,e,q,r,s,h,i=(p.at(k,z) for p in data)
    Y=-i/h
    X=-(q*Y+s)/r
    b=1-X**2
    d=1-k/(2*z)
    t=1+z**2/4
    V=d**2/2+2*d/3-3*d*b/4+z**2*(z**2/4-Q(1,2))/t**2
    assert (X**2-Y).has(0)
    assert (a*Y**2+c*Y+e).has(0)
    assert (b**2/4+(2*d+1)*b-d**2-2*d/3-z**2/t).has(0)
    assert (V-z*X).has(0) and V.sign()==z.sign()*X.sign()
    assert z.sign() and X.sign() and V.sign()
    assert (b+1).sign() and (b-1).sign()
    assert (z-k/4).sign() and (z-k/2).sign() and (z-1).sign()
    if (z-k/4).sign()<0: flag='L'
    elif (b+1).sign()<0: flag='M'
    elif (b-1).sign()>0: flag='U'
    elif X.sign()<0: flag='S'
    elif (z-k/2).sign()<0: flag='a'
    elif (z-1).sign()<0: flag='b'
    else: flag='c'
    return X,b,d,t,V,flag

def floor_sqrt(r):
    assert r>0
    return isqrt(r.numerator//r.denominator)

def jump(k,z,X,b,d,t,L):
    q=X**-2
    v=X**-3
    al=2*z/k
    s=v*(d-3*b/2)/(3*z*al)
    pi=v*(-b/2-d)/(6*z*q)
    phi=2/t
    p=-v*z/(2*t)
    assert (2*q-1).lo>0 and (2*al-1).lo>0
    # Residual enclosure from directly differentiating the isotropic diagonal Hamiltonian.
    m=q*pi
    lam=3*m
    H=3*m*m-lam*lam/2-al*s*lam/2+al**2*s**2/8
    factor=2*m-lam-al*s/2
    rhs=[3*al/v*q*factor,
         -3*al/v*(pi*factor-H/(2*q))+al*p**2/(4*q*v)-al*v*phi**2/(16*q),
         3*al/v*(-al*lam/2+al**2*s/4),
         -3/v*(H-al*s*lam/2+al**2*s**2/4)-p**2/(2*v)-v*phi**2/8,
         al*p/v,-al*v*phi/4]
    delta=[2*(q-1),2*(pi+Q(1,3)),2*(al-1),2*s,2*(phi-2),2*p]
    for u,f in zip(delta,rhs):
        err=u-k*f
        assert err.has(0) and err.hi-err.lo<Q(1,10**18)
    squares=[3*delta[0]**2+delta[2]**2,3*delta[1]**2+delta[3]**2,
             delta[4]**2,delta[5]**2]
    j=Box(max(v.lo for v in squares),max(v.hi for v in squares))
    n=floor_sqrt(j.lo*10**12)
    assert Q(n,10**6)**2<j.lo<=j.hi<Q(n+1,10**6)**2
    return n,accept(j,k,L),accept(j/4,k,L),j

def accept(j,k,L):
    # j is the square of the increment. 3 < pi < 22/7 suffices.
    if j.hi<=k or (j.hi-k)**2<Q(6,L): return True
    assert j.lo>k and (j.lo-k)**2>Q(44,7*L)
    return False

def bounds(B,digits=12):
    scale=10**digits
    return [int(B.lo*scale//1),int(-((-B.hi*scale)//1))]

def samples(P,data,record):
    for k,L,nn,flags,expected,yes in cases:
        f=primitive(P.z_array(k))
        ST=Sturm(f)
        assert not ST.gcd_degree
        assert ST.count('-inf',-4)==ST.count(4,'+inf')==0
        neg=ST.isolate(-4,0)
        pos=ST.isolate(0,4)
        assert len(neg)==nn and len(pos)==len(flags)
        sig=''
        accepted=[]
        midpoint_error=[]
        jumps=[]
        b_locs=[]
        roots=[]
        for a,bnd in neg+pos:
            z=Box(*narrow(f,(a,bnd),120))
            X,b,d,t,V,flag=signed_recovery(k,z,data)
            item={'z':[str(z.lo),str(z.hi)],'X_e12':bounds(X),'b_e12':bounds(b),'V_e12':bounds(V)}
            roots.append(item)
            if z.sign()<0:
                item['flag']='negative'
                continue
            item['flag']=flag
            sig+=flag
            if flag=='b':
                b_locs.append((z-Q(1,2)).sign())
            if flag in 'abc':
                assert z.lo>k/4 and -1<b.lo<=b.hi<1 and X.lo>0 and V.lo>0, 'admissibility'
                n,ok,bad_test,j=jump(k,z,X,b,d,t,L)
                jumps.append(n)
                if ok: accepted.append(len(jumps))
                if bad_test: midpoint_error.append(len(jumps))
                item.update(floor_e6=n,accept=ok,J2_e12=bounds(j))
        assert sig==flags, 'root classes'
        assert jumps==expected, 'endpoint jump floors'
        assert yes==accepted, 'increment decisions'
        if k==Q(1,100):
            assert b_locs==[-1,1]
        if k==Q(3,20):
            assert accepted==[] and midpoint_error==[2]
        assert sig.count('S')==2
        print('k',k,'Sturm V(-inf,0,+inf)',[ST.v(x) for x in ('-inf',0,'+inf')],
              'neg,pos',len(neg),len(pos),'flags',sig,'J_e6',jumps,'pass',accepted,
              'wrong half-increment pass',midpoint_error,flush=True)
        record[str(k)]={'L':L,'roots':roots,
                        'sturm':[ST.v(x) for x in ('-inf',0,'+inf')],
                        'no_sign_filter':sum(1 for c in sig if c in 'abcS'),
                        'wrong_half_pass':midpoint_error}

if __name__=='__main__':
    P,data,hi,borders=derive()
    samples(P,data,{})

