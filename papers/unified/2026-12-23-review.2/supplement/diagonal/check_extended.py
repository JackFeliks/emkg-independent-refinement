from sympy import *
if not __debug__: raise SystemExit("Run without -O. Assertions are required.")
A=Matrix(symbols('A0:3'))
E=Matrix(symbols('E0:3'))
r=Matrix(symbols('r0:3'))
beta=Matrix(symbols('b0:3'))
p=Matrix(symbols('p0:2'))
phi=Matrix(symbols('phi0:2'))
J=Matrix([[0,-1],[1,0]])
h,v,alpha,k,mu=symbols('h v alpha k mu',positive=True)
def sym(n):
 B=Matrix(3,3, symbols(n+'0:9'))
 return (B+B.T)/2
q=sym('q')
Q=sym('Q')
z=k*alpha/2
u=A.applyfunc(lambda x:sin(h*x)/h)
w=A.applyfunc(lambda x:(1-cos(h*x))/h)
a=A.applyfunc(lambda x:cos(h*x))
b=A.applyfunc(lambda x:sin(h*x))
C=p.dot(J*phi)
D=u.dot(Q*u)+w.dot(Q*w)
M=D+mu**2
H=-3*alpha**3/(2*v)*r.dot(Q*r)+alpha/(2*v)*(E.dot(q*E)+p.dot(p))+alpha*v/2*phi.dot(phi)*M+beta.dot(u)*C
def grad(x): return Matrix([H.diff(xi) for xi in x])
def verify(x):
 for xi in x: assert xi.expand()==0, xi
verify(k/2*grad(r)+3*k*alpha**3/(2*v)*Q*r)
verify(k/2*grad(beta)-k/2*u*C)
verify(k/2*grad(phi)-z*v*M*phi+k/2*beta.dot(u)*J*p)
verify(k/2*grad(E)-z/v*q*E)
verify(k/2*grad(A).subs(dict.fromkeys(beta,0))-z*v*phi.dot(phi)*(a.multiply_elementwise(Q*u)+b.multiply_elementwise(Q*w)))
assert Rational(5,3)*(Rational(1,2)+Rational(1,6)+Rational(1,2))*Rational(1,10)**2<Rational(5,7)
assert Rational(44,7*128)<(Rational(16,25)-Rational(3,8))**2
print('all symbolic checks passed')
