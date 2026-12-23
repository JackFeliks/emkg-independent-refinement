"""Independent symbolic substitutions for Section 3, including the cubic defect.
All symbols are rational indeterminates. The square-root relation is imposed
only after the anisotropy subtraction. Python >= 3.10, SymPy >= 1.12.
"""
from sympy import symbols, expand, cancel, factor, Rational as R, sqrt, Matrix, diff

def zero(*args):
    for x in args:
        if cancel(x)!=0:
            raise ArithmeticError(factor(x))

z,v = symbols('z v',positive=True)
d = symbols('d',real=True)
B = symbols('b1:4')
S = sum(B)
t = 1+z**2/4
eta = d-S/2
alpha = 1/(1-d)
halfk = z/alpha
s = v*eta/(3*z*alpha)
q = [1/(1-u) for u in B]
pi = [v*(1-u)*(u-S/2-d)/(6*z) for u in B]
phi,p = 2/t,-v*z/(2*t)
a = [3*(x*y+alpha*s/2)/v for x,y in zip(q,pi)]
theta = -sum(a)/2
H = [x+theta for x in a]
g = 3*alpha**3*s/v
K = alpha*v*(sum(x**2 for x in H)-theta**2)/3
U = v*g**2/(6*alpha**3)
V = alpha*p**2/(2*v)
W = alpha*v*phi**2/8
zero(alpha-1-halfk*(alpha**2*theta+g),phi-2-halfk*alpha*p/v,p+halfk*alpha*v*phi/4)
delta = sum(b**2 for b in B)-S**2
srow = delta/12+eta**2/2+eta/3+eta*S/6+z**2/(2*t)
sdot = -(K+3*U+V+W)/alpha-s*alpha*theta
zero((s-halfk*sdot)*z*alpha/v-srow)
rows = []
for x,y,u,j in zip(q,pi,B,H):
    zero(x-1-halfk*2*alpha*x*j)
    pdot = (K+U+V-W)/(2*x)-2*alpha*y*j
    row = (1+u)*(u-S/2-d)+2*z/(v*(1-u))-delta/4-eta**2/2-3*z**2*(z**2-4)/(8*t**2)
    zero((y+R(1,3)-halfk*pdot)*6*z*x/v-row)
    rows.append(row)
for i,j in [(0,1),(0,2),(1,2)]:
    u,w = B[i],B[j]
    zero(rows[i]-rows[j]-(u-w)*(1-d+u+w-S/2+2*z/(v*(1-u)*(1-w))))

r,c,b = symbols('r c b')
# v^-1 = (1-r)*sqrt(1-c), with 2z/sqrt(1-c)=d-1-c/2.
row3 = rows[2].subs({B[0]:r,B[1]:r,B[2]:c,v:2*z/((1-r)*(1-c)*(d-1-c/2))})
zero(row3-c**2/2+(d+c/2)**2/2+1-3*z**2*(4-z**2)/(8*t**2))
A = b*b/4+(2*d+1)*b-d*d-2*d/3-z*z/t
Vb = d*d/2+2*d/3-3*d*b/4+z*z*(z*z/4-R(1,2))/t**2
sub = {u:b for u in B}
zero(srow.subs(sub)+A/2,rows[0].subs(sub).subs(v,1/(1-b)**R(3,2))+A/2+2*(Vb-z*sqrt(1-b)))
print('Reconstruction, three differences, anisotropy cancellation and unsquared reduction agree.')

# The moving family is checked directly by differentiating the diagonal
# Hamiltonian. Each diagonal coordinate and momentum is independent.
qs = symbols('q0:3', positive=True)
ps = symbols('P0:3')
al,sg,ph,pm = symbols('al sg ph pm')
vol = sqrt(qs[0]*qs[1]*qs[2])
m = [x*y for x,y in zip(qs,ps)]
ham = 3*al/vol*(sum(u*u for u in m)-sum(m)**2/2-al*sg*sum(m)/2+al**2*sg**2/8)+al*pm**2/(2*vol)+al*vol*ph**2/8
X = [*qs,*ps,al,sg,ph,pm]
f = [*[diff(ham,j) for j in ps],*[-diff(ham,j) for j in qs],diff(ham,sg),-diff(ham,al),diff(ham,pm),-diff(ham,ph)]
l = symbols('l',positive=True)
rho = l-1
u = symbols('u',positive=True)
cs = 1/(1-u)
path = Matrix([*([l]*3),*([-cs*(1+rho/2)/3]*3),1+3*rho/2,0,2*cs,-rho/2])
step = 2*u*(1-u)
mid = dict(zip(X,path.subs(l,1)))
zero(*(path.subs(l,1+u)-path.subs(l,1-u)-step*Matrix(f).subs(mid)))
perp = diff(ham,al).subs(dict(zip(X,path)))
zero(perp-rho**2*(1-cs**2*l**2)/(8*l**R(3,2)))
zero(perp.subs(l,1),perp.subs(l,1-u),perp.subs(l,1+u)+u**3/(2*(1-u)**2*(1+u)**R(3,2)))
zero((perp.subs(l,1+u)/step**3).limit(u,0,dir='+')+R(1,16))
print('All ten midpoint residuals vanish. The outgoing constraint divided by k^3 tends to -1/16.')

