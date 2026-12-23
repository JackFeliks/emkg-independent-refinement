from sympy import *
if not __debug__: raise SystemExit("Run without -O. Assertions are required.")
q=Matrix(symbols('q0:3',positive=True))
pi=Matrix(symbols('pi0:3'))
alpha,v,s,phi,p=symbols('alpha v s phi p')
m=q.multiply_elementwise(pi)
tau=sum(m)
a=3*(m+ones(3,1)*alpha*s/2)/v
theta=-sum(a)/2
H=a+ones(3,1)*theta
g=3*alpha**3*s/v
K=alpha*v*(H.dot(H)-theta**2)/3
U=v*g**2/(6*alpha**3)
V=alpha*p**2/(2*v)
W=alpha*v*phi**2/8
ham=3*alpha/v*(m.dot(m)-tau**2/2-alpha*s*tau/2+alpha**2*s**2/8)+V+W
assert (ham-K-U-V-W).expand()==0
for i in range(3):
 assert (ham.diff(pi[i])-2*alpha*q[i]*H[i]).expand()==0
 assert (-ham.diff(q[i])-ham.diff(v)*v/(2*q[i])-(K+U+V-W)/(2*q[i])+2*alpha*pi[i]*H[i]).expand()==0
assert (ham.diff(s)-alpha**2*theta-g).expand()==0
assert (-ham.diff(alpha)+(K+3*U+V+W)/alpha+s*alpha*theta).expand()==0
assert (ham.diff(p)-alpha*p/v).expand()==0
assert (ham.diff(phi)-alpha*v*phi/4).expand()==0
print('all Hamiltonian identities verified')
