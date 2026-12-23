"""A separate test excluding other roots in the whole jump budget, within the sector."""
from spatial import o,np,ct,weights,start,seed_bound,upper,pt,Q,hi,S,json
from rigorous import I,AD,box
import homogeneous as hom
import component
dll=ct.CDLL(str(o.BASE/'isolate.so'))
dll.narrow.argtypes=[ct.c_int,o.arr,o.arr,o.arr,ct.c_double,ct.c_double,ct.c_double,ct.c_int,o.arr]

def budget(L,k):
    return (pt(2*hi/L).sqrt()+pt(k)).sqrt().u

def diagonal(L,k,cap=20):
    beta=budget(L,k)
    X=list(map(pt,hom.start))
    Y=[box(z,beta) for z in X]
    rows=[]
    for i in range(cap+1):
        m=[(a+b)/2 for a,b in zip(X,Y)]
        f=hom.rates([AD(a,row) for a,row in zip(m,hom.eye)])
        q=max(sum((pt(k)*v/2).mag() for v in z.g) for z in f)
        rows.append(dict(q=q,width=max(z.u-z.l for z in Y)))
        if q<S:return 'at_most_one',rows
        Z=[a+pt(k)*b.v for a,b in zip(X,f)]
        if any(a.l>b.u or a.u<b.l for a,b in zip(Z,Y)):return 'none',rows
        Y=[I(max(a.l,b.l),min(a.u,b.u)) for a,b in zip(Z,Y)]
    return 'undecided',rows

def narrow(x,old,k,cap=20):
    x,old=o.array(x),o.array(old)
    if x.shape!=old.shape or type(k)!=Q or k<=0 or not 1<=cap<=1000:raise ValueError('arguments')
    L=len(x)
    w=weights(L)
    v=np.zeros(3)
    beta=upper(Q(budget(L,k),S))
    code=dll.narrow(L,x,old,w,-upper(-k),upper(k),beta,cap,v)
    status='none' if code==7 else ('at_most_one' if not code and v[0]<1 else 'undecided')
    return dict(status=status,q=None if code else v[0],iterations=int(v[1]),width=v[2],
                code=code,budget_upper=beta,old_hash=o.digest(old),input_hash=o.digest(x))

def spatial(L,k,N=1):
    x=start(L)
    w=weights(L)
    old=np.nextafter(np.broadcast_to(w*seed_bound(x,w),x.shape),np.inf)
    rows=[]
    for i in range(1,N+1):
        y,p=o.propose(x,float(k))
        if y is None:raise ArithmeticError(p)
        gate=o.assess(x,y,k)
        if gate['status']!='numerical':raise ArithmeticError(gate)
        a=narrow(x,old,k)
        new,c=component.validate(x,y,w,old,max(1e-9,10*float(np.max(old/w))),k)
        if new is not None and a['status']=='none':raise ArithmeticError('incompatible bounds')
        a.update(L=L,k=str(k),i=i,existence=c,unique_accepted=new is not None and a['status']=='at_most_one')
        rows.append(a)
        if not a['unique_accepted']:break
        x,old=y,new
    return rows
if __name__=='__main__':
    data=dict(diagonal=[],spatial=[])
    for L in (128,512,8192):
        for k in (Q(1,100),Q(3,8)):
            status,r=diagonal(L,k)
            data['diagonal'].append(dict(L=L,k=str(k),status=status,history=r,scale_bits=224))
            print(L,k,status,len(r),r[0]['q']/S,r[-1]['q']/S,flush=True)
    for L,n in [(8,8),(16,16),(32,16),(32,32),(32,64),(64,64),(128,32),(128,128),(256,256),(512,512)]:
        a=spatial(L,Q(1,25*n))[0]
        data['spatial'].append(a)
        print(L,n,a['status'],a['q'],a['iterations'],a['existence']['status'],flush=True)
    (o.ROOT/'results/isolate.json').write_text(json.dumps(data,indent=2)+'\n')
