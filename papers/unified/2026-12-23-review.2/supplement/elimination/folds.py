"""Independent rational rectangles enclosing both solutions of P=P_z=0."""
from samples import *

def round_to(x,n):
    t=10**n
    return Q(round(x*t),t)

def rectangle(P,data,idx,k,z,kw,zw):
    I=Box(k-kw,k+kw)
    J=Box(z-zw,z+zw)
    pz=P.diff(1)
    pk=P.diff(0)
    pzz=pz.diff(1)
    pk_encl=pk.at(I,J)
    pzz_encl=pzz.at(I,J)
    slope=2*pk_encl/pzz_encl
    assert slope.sign()==1
    # Every vertical slice contains a unique critical point, by the two
    # P_z signs below and the strict P_zz enclosure.
    z_faces=[pz.at(I,t).sign() for t in (J.lo,J.hi)]
    assert z_faces==[-pzz_encl.sign(),pzz_encl.sign()]
    dz=Box(-zw,zw)
    k_faces=[(P.at(t,z)+dz*pz.at(t,z)+(dz**2)*pzz_encl/2).sign()
             for t in (I.lo,I.hi)]
    assert k_faces==[-pk_encl.sign(),pk_encl.sign()]
    # The critical value varies strictly and changes sign. Its sole zero is a fold.
    X,b,d,t,V,flag=signed_recovery(I,J,data)
    if idx==0: assert J.hi<0
    else: assert flag=='b' and X.lo>0 and V.lo>0
    print('fold',idx+1,'k',str(k),'+/-',kw,'z',str(z),'+/-',zw,
          'P(k faces)',k_faces,'Pz(z faces)',z_faces,
          '2Pk/Pzz_e12',bounds(slope),'X_e12',bounds(X),flush=True)
    return dict(k=str(k),kw=str(kw),z=str(z),zw=str(zw),P_faces=k_faces,
                Pz_faces=z_faces,Pk_sign=pk_encl.sign(),Pzz_sign=pzz_encl.sign(),
                C2_e12=bounds(slope),X_e12=bounds(X),V_e12=bounds(V),
                b_e12=bounds(b),location='negative' if idx==0 else flag)

def folds(P,data,D,record):
    for idx,cut in enumerate(cuts):
        a,b=narrow(D,cut,105)
        k=round_to((a+b)/2,31)
        window=[(Q('-1.109'),Q('-1.107')),(Q('.359'),Q('.360'))][idx]
        f=P.diff(1).z_array(k)
        a,b=narrow(f,window,106)
        z=round_to((a+b)/2,27)
        kw,zw=Q(1,10**24),Q(1,10**15)
        assert cut[0]<k-kw<k+kw<cut[1]
        assert window[0]<z-zw<z+zw<window[1]
        record.append(rectangle(P,data,idx,k,z,kw,zw))

if __name__=='__main__':
    P,data,hi,borders=derive()
    D=allchecks(P,hi,borders,{})
    folds(P,data,D,[])

