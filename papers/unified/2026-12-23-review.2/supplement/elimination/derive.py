"""Independent elimination in signed X, with X^2 = 1-b."""
from exact import *

def derive():
    z,k=Z,K
    T=z*z+4
    D=2*z-k
    # F=12 z^2 T A(1-X^2), G=24 z^2 T^2 (V(1-X^2)-zX).
    a=3*z*z*T
    c=-(12*D*z+18*z*z)*T
    e=15*z*z*T+8*D*z*T-3*D*D*T-48*z**4
    q=9*D*z*T*T
    r=-24*z**3*T*T
    s=(3*D*D-D*z)*T*T+96*z**4*(z**2-2)
    raw=sylvester_resultant([e,0,c,0,a],[s,r,q])
    P,ez,eT=raw.deflate()
    print('signed X resultant deflation',ez,eT,'remaining k,z degree',P.degree())
    print('content',gcd(*raw.c.values()),'terms',len(P.c))
    assert (ez,eT)==(4,2) and len(P.c)==90
    assert raw==144*z**4*T**2*P
    assert P.degree()==(8,28)
    assert [(i,v) for (i,j),v in P.c.items() if j==28]==[(0,P.c[0,28])]
    assert [(i,v) for (i,j),v in P.c.items() if j==0]==[(8,P.c[8,0])]
    assert (P.c[0,28],P.c[8,0])==(-200448,5308416)
    print('P[z^28]',P.c[0,28],'P[z^0]/k^8',P.c[8,0])
    # Work in Y=X^2. The remainder aJ-q^2 F = h Y+i = -h b+(h+i).
    # J=(qY+s)^2-r^2Y is the cleared squared equation.
    h=a*(2*q*s-r*r)-q*q*c
    i=a*s*s-q*q*e
    assert a*i*i-c*i*h+e*h*h==a*raw
    denomP=4*(a*(24*z*z*T*T)**2)**2
    # Direct identity for the paper's rational P:
    # A(-I/H)*H^2 = a*raw / (12*z^2*T * (a*(24*z^2*T^2)^2)^2).
    # a/(12*z^2*T) = 1/4. Verify no remaining denominator can cancel P.
    constant,dz,dT=denomP.deflate()
    assert constant.degree()==(0,0) and (dz,dT)==(12,10)
    assert ez<=12 and eT<=10
    H,H_z,H_T=(-h).deflate()
    I,I_z,I_T=(h+i).deflate()
    assert H_z<=6 and H_T<=5 and I_z<=6 and I_T<=5
    assert H.degree()==(3,9) and I.degree()==(4,14)
    print('H,I deflated powers and degrees',H_z,H_T,H.degree(),I_z,I_T,I.degree())
    borders=[]
    for b in (1,-1):
        Y=1-b
        fa,fz,fT=(a*Y*Y+c*Y+e).deflate()
        jb,jz,jT=((q*Y+s)**2-r*r*Y).deflate()
        assert fz<=2 and fT<=1 and jz<=4 and jT<=4
        borders.append((fa,jb))
    return P,(a,c,e,q,r,s,h,i),(H,I),borders

def check_grid(P):
    """Check all coefficients against the rational b-remainder by unisolvence.

    Both sides after clearing denominators have bidegree at most (8,28).
    These 261 evaluations use Fraction only, including evaluation of P.
    The code here uses no signed-X coefficients or polynomial division code.
    """
    for k in range(1,10):
        for z in range(1,30):
            d=1-Q(k,2*z)
            t=1+Q(z*z,4)
            # A=b^2/4+A1*b+A0, V=V1*b+V0.
            A1=2*d+1
            A0=-d*d-2*d/3-z*z/t
            V1=-3*d/4
            V0=d*d/2+2*d/3+z*z*(Q(z*z,4)-Q(1,2))/t**2
            # B - 4*V1^2*A = H*b + I.
            H=2*V0*V1+z*z-4*V1**2*A1
            I=V0**2-z*z-4*V1**2*A0
            E=I**2/4-A1*I*H+A0*H**2
            value=sum(c*k**i*z**j for (i,j),c in P.c.items())
            assert value==82944*z**8*(z*z+4)**8*E, ('remainder mismatch',k,z)
    print('rational b-remainder agrees at all 9 x 29 interpolation nodes')

def boundaries(P,hi,borders):
    pairs=[hi,*borders]
    checks=[('Res(H,I)',16,28),('b=1',8,16),('b=-1',8,20)]
    for (f,g),(name,m,n) in zip(pairs,checks):
        yield (name,m,n,elim_z(f,g))
    for div,m,n in ((4,8,20),(2,12,16)):
        yield ('z=k/'+str(div),m,n,primitive(
            sum(v*div**(28-j)*K**(i+j) for (i,j),v in P.c.items()).k_array()))
    for div in (1,2):
        yield ('z=1/'+str(div),0,8,primitive(
            sum(v*div**(28-j)*K**i for (i,j),v in P.c.items()).k_array()))
    yield ('disc',72,144,elim_z(P,P.diff(1)))

def signvar(f,l,r):
    """Ancillary check of the paper's variation column with exact Horner substitution."""
    pol=[Q(f[-1])]
    for n,c in enumerate(reversed(f[:-1]),1):
        pol=[l*u+r*v+c*comb(n,i) for i,(u,v) in enumerate(zip(pol+[0],[0]+pol))]
    assert pol[0] and pol[-1]
    sig=[sg(c) for c in pol if c]
    return sum(a!=b for a,b in zip(sig,sig[1:]))

cuts=[(Q("0.10822"),Q("0.10823")),(Q("0.344261"),Q("0.344263"))]
def allchecks(P,hi,borders,record):
    for name,m,n,full in boundaries(P,hi,borders):
        assert len(full)==m+n+1 and not any(full[:m]) and full[m]
        f=full[m:]
        stop=Q(1,100) if name=='z=1/2' else Q(3,8)
        chain=Sturm(f)
        st=[chain.v(0),chain.v(stop)]
        V=signvar(f,0,stop)
        print(name,'m,n',m,n,'Sturm',st,'Descartes',V,'gcd degree',chain.gcd_degree,flush=True)
        record[name]=dict(m=m,coeffs=f,sturm=st,descartes=V)
        assert st[0]-st[1]==V==(2 if name=='disc' else 0)
        if name=='disc':
            for l,r in cuts:
                assert chain.count(l,r)==signvar(f,l,r)==1
                assert sg(peval(f,l))*sg(peval(f,r))==-1
                print('disc subinterval',l,r,'Sturm',chain.v(l),chain.v(r))
            return f

if __name__=='__main__':
    P,data,hi,borders=derive()
    allchecks(P,hi,borders,{})

