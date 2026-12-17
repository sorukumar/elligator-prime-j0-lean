import sympy as sp, pickle
x,y,x0,b=sp.symbols('x y x0 b')
g0=x0**3+4*b
def red(T,G,gens):
    Q,r=sp.reduced(sp.expand(T),G,*gens,order='lex'); assert sp.expand(r)==0,sp.factor(r); return Q
NumP=lambda t: t**3-2*x0*t**2+7*x0**2*t-3*x0**3
YcP=lambda t: (t-x0)**3-6*x0**2*t
NumD=lambda t: t**3+6*x0*t**2+3*x0**2*t-19*x0**3
YcD=lambda t: t**3+9*x0*t**2+33*x0**2*t+47*x0**3
q=x**2+x0*x+x0**2
cub=x**3-3*x0*x**2-51*x0**2*x-100*x0**3
A=-30*x0**2; B=253*b
def psi3(a,bb): return 3*x**4+6*a*x**2+12*bb*x-a**2
def NUMY(a,bb): return (-3*a**6 - 90*a**5*x**2 - 132*a**4*bb*x - 185*a**4*x**4 - 96*a**3*bb**2 - 80*a**3*bb*x**3 - 92*a**3*x**6 - 624*a**2*bb**2*x**2 + 264*a**2*bb*x**5 - 165*a**2*x**8 - 896*a*bb**3*x - 960*a*bb**2*x**4 - 528*a*bb*x**7 + 22*a*x**10 - 512*bb**4 - 320*bb**3*x**3 - 1776*bb**2*x**6 + 220*bb*x**9 + x**12)
def t3X(a,bb,P):
    gg=x**3+a*x+bb; return x-8*(3*x**2+a)*gg/P+64*gg**3/P**2
res={}
# factorizations
print('psi3 E fac:', red(psi3(0,b)-3*x*(x-x0)*q,[g0],(x0,x,b)))
print('psi3 Eprime fac:', red(psi3(A,B)-3*(x+3*x0)*cub,[g0],(x0,x,b)))
res['fE']=red(psi3(0,b)-3*x*(x-x0)*q,[g0],(x0,x,b))[0]
res['fEp']=red(psi3(A,B)-3*(x+3*x0)*cub,[g0],(x0,x,b))[0]
# dual∘psi
X=NumP(x)/(x-x0)**2; Xp3=x*q/(x-x0)**2  # X+3x0
P1=3*x*(x-x0)*q
LX=NumD(X)/(9*Xp3**2); RX=t3X(0,b,P1)
DEN=9*x**2*(x-x0)**2*q**2
N=sp.cancel((LX-RX)*DEN); assert sp.denom(sp.together(N))==1
res['dX']=(sp.expand(N),DEN,red(N,[g0],(x0,x,b))[0])
Yv=YcP(x)/(x-x0)**3  # isoY = y*Yv
LY=Yv*YcD(X)/(27*Xp3**3); RY=NUMY(0,b)/P1**3
DENY=27*x**3*(x-x0)**3*q**3
N=sp.cancel((LY-RY)*DENY); assert sp.denom(sp.together(N))==1
res['dY']=(sp.expand(N),DENY,red(N,[g0],(x0,x,b))[0])
# psi∘dual
X=NumD(x)/(9*(x+3*x0)**2); Xm=cub/(9*(x+3*x0)**2)
P2=3*(x+3*x0)*cub
LX=NumP(X)/Xm**2; RX=t3X(A,B,P2)
DEN=(x+3*x0)**2*cub**2
N=sp.cancel((LX-RX)*DEN); dd=sp.denom(sp.together(N)); assert dd.is_number; DEN=DEN*dd; N=sp.cancel(N*dd)
res['pX']=(sp.expand(N),DEN,red(N,[g0],(x0,x,b))[0])
Yv=YcD(x)/(27*(x+3*x0)**3)
LY=Yv*YcP(X)/Xm**3; RY=NUMY(A,B)/P2**3
DENY=(x+3*x0)**3*cub**3
N=sp.cancel((LY-RY)*DENY); dd=sp.denom(sp.together(N)); assert dd.is_number; DENY=DENY*dd; N=sp.cancel(N*dd)
res['pY']=(sp.expand(N),DENY,red(N,[g0],(x0,x,b))[0])
for k in ['dX','dY','pX','pY']: print(k,len(sp.Add.make_args(res[k][0])),len(sp.Add.make_args(sp.expand(res[k][2]))))
# Bezout: g'(x) and cub(x) (with b=-x0^3/4) have no common root unless x0=0
gp=(x**3+A*x+B).subs(b,-x0**3/4)
s,t,h=sp.gcdex(sp.Poly(gp,x),sp.Poly(cub,x))
print('gcd',h)
s=s.as_expr(); t=t.as_expr(); h=h.as_expr()
# s*gp+t*cub = h ; clear denominators
den=sp.lcm([sp.fraction(sp.together(c))[1] for c in sp.Poly(sp.expand(s),x).coeffs()+sp.Poly(sp.expand(t),x).coeffs()])
print('den',den)
res['bez']=(sp.expand(s*den),sp.expand(t*den),sp.factor(h*den))
print('bez rhs',res['bez'][2])
pickle.dump({k:tuple(str(z) for z in v) if isinstance(v,tuple) else str(v) for k,v in res.items()},open('/tmp/epscratch/comp_cert.pkl','wb'))
