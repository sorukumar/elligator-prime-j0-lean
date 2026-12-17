import sympy as sp
x,y,a,b,x0,Pp=sp.symbols('x y a b x0 PP')
def S(e): return '('+str(e).replace('**','^')+')'
def red(T,G,gens):
    Q,r=sp.reduced(sp.expand(T),G,*gens,order='lex'); assert sp.expand(r)==0,sp.factor(r); return Q
g=x**3+a*x+b
psi3=3*x**4+6*a*x**2+12*b*x-a**2
l=(3*x**2+a)/(2*y)
m=-l+8*y**3/Pp
X3e=m**2-2*x+Pp/(4*y**2)
X3t=x-8*(3*x**2+a)*g/Pp+64*g**3/Pp**2
d=-Pp/(4*y**2)
Y3e=-(m*(X3e-x-d)-l*d-y)
NUMY=sp.numer(sp.together(sp.Symbol('dummy')))
# closed Y3/y from previous run
Y3c=(-3*a**6 - 90*a**5*x**2 - 132*a**4*b*x - 185*a**4*x**4 - 96*a**3*b**2 - 80*a**3*b*x**3 - 92*a**3*x**6 - 624*a**2*b**2*x**2 + 264*a**2*b*x**5 - 165*a**2*x**8 - 896*a*b**3*x - 960*a*b**2*x**4 - 528*a*b*x**7 + 22*a*x**10 - 512*b**4 - 320*b**3*x**3 - 1776*b**2*x**6 + 220*b*x**9 + x**12)
out={}
for name,E,T,den in [('X',X3e,X3t,4*y**2*Pp**2),('Y',Y3e,y*Y3c/Pp**3,8*y**3*Pp**3)]:
    N=sp.expand(sp.cancel((E-T)*den))
    assert sp.denom(sp.together(N))==1, name
    q=red(N,[sp.expand(y**2-g),sp.expand(Pp-psi3)],(y,Pp,x,a,b))
    out[name]=(N,den,q)
    print(name,'N terms',len(sp.Add.make_args(N)),[len(sp.Add.make_args(sp.expand(z))) for z in q])
import pickle; pickle.dump({k:(str(v[0]),str(v[1]),[str(z) for z in v[2]]) for k,v in out.items()},open('/tmp/epscratch/triple_cert.pkl','wb'))
