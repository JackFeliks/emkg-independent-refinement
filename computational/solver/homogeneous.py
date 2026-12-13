"""Krawczyk-type uniform inclusion on all ten diagonal variables, including uncertain input."""
from decimal import Decimal as D, localcontext
from fractions import Fraction as Q
from pathlib import Path
import math,sys,types,json
import numpy as np
from rigorous import I,AD,S,pt,box,ceildiv
root=Path(__file__).resolve().parent
sys.path[:0]=[str(root.parent/'EMKG-independent-test/cubic'),str(root.parent/'EMKG-branch/numerics')]
import solve,continuation,guard
# Same source expression. Replace Decimal constants by exact rationals for AD.
rates=types.FunctionType(solve.rates.__code__,dict(KAPPA=3,MASS=Q(1,2)),'rates',(1,))
start=(1,1,1,Q(-1,3),Q(-1,3),Q(-1,3),1,0,2,0)
eye=[[pt(int(i==j)) for j in range(10)] for i in range(10)]
def mul(A,z):return [sum(a*b for a,b in zip(row,z)) for row in A]

def check(x,y,k,e,r,L=128,identity=False,halfwidth=0):
    """x,y,k rational, e,r nonnegative integers in units 2^-224."""
    if len(x)!=10 or len(y)!=10 or min(e,r)<0 or k<halfwidth or halfwidth<0 or L<1:raise ValueError('input')
    X=[box(a,e) for a in x]
    Y=[box(a,r) for a in y]
    if min(z[i].l for i in (0,1,2,6) for z in (X,Y))<=0:raise ArithmeticError('domain')
    K=I(pt(k-halfwidth).l,pt(k+halfwidth).u)
    f=rates([(pt(a)+pt(b))/2 for a,b in zip(x,y)])
    R=[pt(b)-pt(a)-K*v for a,b,v in zip(x,y,f)]
    df=rates([AD((a+b)/2,row) for a,b,row in zip(X,Y,eye)])
    G=[[K*v/2 for v in a.g] for a in df]
    # The untrusted approximate inverse is reinterpreted as exact dyadics.
    U=np.array([[(v.l+v.u)/(2*S) for v in row] for row in G])
    A=np.eye(10) if identity else np.linalg.inv(np.eye(10)-U)
    A=[[pt(float(v)) for v in row] for row in A]
    AG=list(zip(*(mul(A,col) for col in zip(*G))))
    q=max(sum((d-a+g).mag() for d,a,g in zip(idrow,arow,grow))
          for idrow,arow,grow in zip(eye,A,AG))
    b=max(sum((a+g).mag() for a,g in zip(arow,grow)) for arow,grow in zip(A,AG))
    d=max(z.mag() for z in mul(A,R))
    inclusion=q<S and S*d+b*e+q*r<=S*r
    # S*Enew >= S*(d+b*e/S)/(1-q/S) in grid units.
    out=ceildiv(S*d+b*e,S-q) if inclusion else None
    diff=[a-bb for a,bb in zip(Y,X)]
    slot=[sum(diff[j]**2 for j in group) for group in ((0,1,2,6),(3,4,5,7),(8,),(9,))]
    lo,hi=guard.pi_interval()
    budget2=I(pt(2*lo/L).l,pt(2*hi/L).u).sqrt()+K
    fits=max(z.u for z in slot)<=budget2.l
    fails=max(z.l for z in slot)>budget2.u
    status='undecided'
    if inclusion and fits:status='certified'
    if inclusion and fails:status='certified_root_outside_jump'
    return dict(status=status,L=L,k=str(k),halfwidth=str(halfwidth),scale_bits=224,q=q,b=b,d=d,e=e,r=r,out=out,
                residual=max(z.mag() for z in R),jump2_upper=max(z.u for z in slot),
                jump2_lower=max(z.l for z in slot),budget2_lower=budget2.l,budget2_upper=budget2.u,
                center_x=list(map(str,x)),center_y=list(map(str,y)))

def candidates(k):
    # Four sign brackets from RootFourth, RootSmall and RootRemote.
    def gap(z):
        d=1-k/(2*z)
        t=1+z*z/4
        B=2*(((2*d+1)**2+d*d+2*d/3+z*z/t).sqrt()-(2*d+1))
        g=d*d/2+2*d/3-3*d*B/4+z*z*(z*z/4-D('.5'))/(t*t)-z*(1-B).sqrt()
        return g,d,B
    windows=[(k*D('.31'),k*D('.3125'))]
    if k<=D('.01'):
        windows.extend([(k/2,k*(1+2*k)/2),(D('.5'),D(1)),(D(1),D('1.5'))])
    elif k==D('.375'):windows.append((D('1.47'),D('1.49')))
    else: raise ValueError('no specified brackets')
    for l,u in windows:
        g0=gap(l)[0]
        if g0*gap(u)[0]>=0:raise ArithmeticError('lost sign bracket')
        for _ in range(220):
            z=(l+u)/2
            g,d,B=gap(z)
            if g*g0>0:l=z
            else:u=z
        yield continuation.reconstruct(z,(d,B))

def dec(q):return D(q.numerator)/D(q.denominator)
def main():
    rows=[]
    for t,count in [('.01',4),('.375',2)]:
        k=D(t)
        x=solve.initial(D(0))
        for i,y in enumerate(candidates(k)):
            if solve.norm_inf(solve.residual(x,y,k))>D('1e-49'):raise ValueError('reconstruction')
            c=check(start,tuple(map(Q,y)),Q(k),0,pt(Q('1e-32')).u)
            c.update(trial='roots',index=i)
            rows.append(c)
            print(t,i,'lapse',float(y[6]),'R<=',c['residual']/S,'q<=',c['q']/S,
                  'error<=',(c['out'] or 0)/S if c['out'] is not None else None,c['status'])
        block=rows[-count:]
        if sum(r['status']=='certified' for r in block)!=(1 if count==4 else 0) or any(
                r['status']=='undecided' for r in block): raise ArithmeticError('root control')
        if any(Q(a['center_y'][6])+Q(a['r'],S)>=Q(b['center_y'][6])-Q(b['r'],S)
               for a,b in zip(block,block[1:])):raise ValueError('overlap')
    try:solve.step(solve.initial(D(0)),D('.375'),D('1e-60'))
    except ArithmeticError as err:print('3/8 Newton nonconvergence:',err)
    else:raise ValueError('control not sensitive')
    # Deliberately wrong mixed slicing sign, evaluated against the intended dynamics.
    wrong,err,_=solve.step(solve.initial(D(0)),D('.01'),D('1e-60'),alpha=-1)
    bad=check(start,tuple(map(Q,wrong)),Q(1,100),0,pt(Q('1e-12')).u)
    print('wrong sign self residual',err,'intended residual upper',bad['residual']/S,
          'jump fits',bad['jump2_upper']<bad['budget2_lower'],bad['status'])
    if bad['status']!='undecided' or bad['jump2_upper']>bad['budget2_lower']:raise ValueError('sign')
    trueerr=solve.norm_inf(solve.residual(solve.initial(D(0)),wrong,D('.01')))
    if trueerr<D('.01'):raise ValueError('mixed sign')
    bad.update(trial='sign',index=0,true_residual=str(trueerr))
    rows.append(bad)
    x=start
    e=0
    for j in range(32):
        y,_,_=solve.step(tuple(map(dec,x)),D('.01'),D('1e-60'))
        y=tuple(Q(float(v)) for v in y)
        r=2*e+pt(Q('1e-14')).u
        c=check(x,y,Q(1,100),e,r)
        if c['status']!='certified':raise ValueError(c)
        c.update(trial='chain',index=j+1)
        rows.append(c)
        x,e=y,c['out']
    print('32 binary64 endpoints, T=.32, final infinity error <=',e/S,
          'max q',max(r['q']/S for r in rows if r['trial']=='chain'))
    (root/'results/homogeneous.json').write_text(json.dumps(rows,indent=2)+'\n')

if __name__=='__main__':
    with localcontext() as ctx:
        ctx.prec=85
        main()
