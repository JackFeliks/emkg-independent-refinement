"""Reproduce the *illustration* in branches.pdf, independently of the exact count.
Run in this directory with matplotlib, numpy, scipy, sympy, and Python 3.10+.
"""
import matplotlib
matplotlib.use('Agg')
import matplotlib.pyplot as plt
import numpy as np
from scipy.optimize import root
import sympy as sp
from pathlib import Path
src=Path(__file__).with_name('verify_roots.py').read_text()
exec(src[:src.index('def discriminant():')])
coeffs=sp.lambdify(k,sp.Poly(P.as_expr(),z).all_coeffs(),'numpy')
bfun=sp.lambdify([k,z],-I/H,'numpy')
def eq(k,z,b):
    t=1+z*z/4
    d=1-k/(2*z)
    return [b*b/4+(2*d+1)*b-d*d-2*d/3-z*z/t,d*d/2+2*d/3-3*d*b/4+z*z*(z*z/4-.5)/t**2-z*np.sqrt(1-b)]
def solve(K):
    out=[]
    for r in np.roots(coeffs(K)):
        if abs(r.imag)>1e-8 or r.real<K/4: continue
        x=r.real
        u=bfun(K,x)
        if abs(u)>=1 or np.linalg.norm(eq(K,x,u))>1.e-4:continue
        X,U=root(lambda p:eq(K,*p),(x,u),tol=1.e-12).x
        assert np.linalg.norm(eq(K,X,U))<1.e-10 and K/4<X and abs(U)<1
        t=1+X*X/4
        d=1-K/(2*X)
        a=2*X/K
        q=1/(1-U)
        v=q**1.5
        pi=-v*(d+U/2)/(6*X*q)
        s=v*(d-3*U/2)/(3*X*a)
        jump=2*max(np.hypot(np.sqrt(3)*(q-1),a-1),np.hypot(np.sqrt(3)*(pi+1/3),s),2-2/t,v*X/(2*t))
        out.append((X,jump))
    return sorted(out)
G=V-z*sp.sqrt(1-b)
jac=A.diff(z)*G.diff(b)-A.diff(b)*G.diff(z)
fg=sp.lambdify([k,z,b],(A,G,jac),'numpy')
crit,xc,bc=root(lambda y:fg(*y),(.34426,.38,.35),tol=1e-12).x
assert .344261<crit<.344263 and np.linalg.norm(fg(crit,xc,bc))<1e-9
ks=np.unique(np.r_[np.linspace(.01,.342,113),.10,.15,crit-np.geomspace(1e-7,.002,20)])
ks2=np.linspace(crit+.000001,.375,24)
a=np.array([solve(K) for K in ks])
a2=np.array([solve(K) for K in ks2])
ink='#182C3E'
teal='#006857'
red='#9C3919'
plt.rcParams.update({'font.size':9,'font.family':'DejaVu Serif','mathtext.fontset':'dejavuserif','axes.spines.top':False,'axes.spines.right':False,'axes.edgecolor':ink,'axes.labelcolor':ink,'xtick.color':ink,'ytick.color':ink,'pdf.fonttype':42})
fig,(ax,ay)=plt.subplots(1,2,figsize=(7.1,2.52))
fig.subplots_adjust(left=.077,right=.985,wspace=.31,top=.88,bottom=.21)
for q in (ax,ay):
    q.grid(axis='y',color='#dfe3e6',lw=.55)
    q.tick_params(labelsize=8,length=2.8)
    q.set_xlabel('Step size $k$',labelpad=3)
    q.set_axisbelow(True)
ax.set_title('(a)   Admissible roots',loc='left',fontsize=10,color=ink)
ay.set_title('(b)   Increment on the branch from zero',loc='left',fontsize=9.6,color=ink)
ax.set_ylabel(r'$z=k\alpha_{\mathrm{mid}}/2$',labelpad=2)
ax.set(xlim=(0,.38),ylim=(0,1.56),xticks=[0,.1,.2,.3,.375],yticks=[0,.5,1,1.5])
ax.set_xticklabels(['0','0.1','0.2','0.3','0.375'])
for i in [0,-1]:
    ax.plot(np.r_[ks,ks2],np.r_[a[:,i,0],a2[:,i,0]],lw=1.35,color=ink)
for i,col in [(1,teal),(2,ink)]:
    ax.plot(np.r_[ks,crit],np.r_[a[:,i,0],xc],color=col,lw=1.5)
ax.plot(crit,xc,'o',color=red,ms=4)
ax.annotate(r'$k_*$',(crit,xc),(.347,.78),color=red,ha='center',arrowprops=dict(arrowstyle='-',color=red,lw=.75))
ax.text(.072,.343,'from zero',color=teal,fontsize=8)
ax.annotate('',(.125,solve(.125)[1][0]),(.125,.33),arrowprops=dict(arrowstyle='-',color=teal,lw=.65))
ay.set(xlim=(0,.211),ylim=(0,.75),xticks=[0,.05,.10,.15,.20],yticks=[0,.2,.4,.6])
ay.set_xticklabels(['0','0.05','0.10','0.15','0.20'])
ay.plot(np.r_[0,ks],np.r_[0,a[:,1,1]],lw=1.6,color=teal)
xx=np.linspace(0,.22,200)
ay.plot(xx,np.sqrt(np.sqrt(2*np.pi/8192)+xx),color=ink,lw=1.35,ls='--')
ay.text(.01,.385,'budget',color=ink,fontsize=8)
ay.text(.013,.072,'jump',color=teal,fontsize=8,ha='left',rotation=38)
for K,lab,col,x0,y0 in [(.10,'passes',teal,.109,.165),(.15,'fails',red,.103,.58)]:
    J=solve(K)[1][1]
    ay.plot(K,J,'o',ms=4,color=col)
    ay.annotate(lab,(K,J),(x0,y0),fontsize=8,color=col,arrowprops=dict(arrowstyle='-',color=col,lw=.75))
fig.savefig('branches.pdf',metadata={'CreationDate':None})
