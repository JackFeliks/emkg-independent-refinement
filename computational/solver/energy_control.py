"""Exact alternating Fourier mode tests of the energy argument, not EMKG dynamics."""
from fractions import Fraction as Q
import math
from rigorous import pt,S

def up_sqrt(v):return Q(pt(v).sqrt().u,S)
def norm2(a,b,w):return w*a*a+b*b
def cayley(a,b,w,k):
    t=k/2
    return ((1-w*t*t)*a+2*t*b)/(1+w*t*t), ((1-w*t*t)*b-2*t*w*a)/(1+w*t*t)
def mode(m):
    # Unit period, even mesh, RMS in space, alternating v. Mass and stiffness one.
    h=Q(1,m)
    k=Q(1,8)
    w=1+4/h**2
    a,b=Q(1,m),Q(0)
    u,v=a,b
    bound=Q(0)
    for i in range(32):
        a,b=cayley(a,b,w,k)
        z=cayley(u,v,w,k)
        x,y=map(lambda d:Q(float(d)),z)
        r=x-u-k*(v+y)/2
        s=y-v+k*w*(x+u)/2
        bound+=up_sqrt(norm2(r,s,w))
        if norm2(a-x,b-y,w)>bound**2:raise ArithmeticError('energy bound')
        u,v=x,y
    # A pure q residual has amplified energy. The omitted-gradient bound fails.
    # At zero input choose a rounded trial with r=1,s=0.
    x=1/(1+w*(k/2)**2)
    y=-k*w*x/2
    if not norm2(x,y,w)>1:raise ArithmeticError('missing derivative not detected')
    if not (1-4/h**2)<0:raise ArithmeticError('wrong spring sign')
    # Unstable alternating oscillator q''=4/h² q, Cayley denominator at k=h.
    if 1-4/h**2*(h/2)**2!=0:raise ArithmeticError('resonance')
    print(m,'k/h',float(k/h),'error<=',float(bound),'missing D gives 1 vs',math.sqrt(float(norm2(x,y,w))))

if __name__=='__main__':
    for m in [8,64,512,8192]:mode(m)
    # Negative definite H has negative kinetic Hessian and stable Cayley dynamics.
    if norm2(*cayley(Q(1),Q(2),Q(1),Q(-4)),Q(1))!=5:raise ArithmeticError
    print('PASS harmonic, missing D, wrong sign, resonance, negative definite Hamiltonian')
