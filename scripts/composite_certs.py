import sympy as sp, pickle
x,y,x0,b,Q,S,Cb=sp.symbols('x y x0 b Q S Cb')
g0=x0**3+4*b
def red(T,G,gens):
    Qs,r=sp.reduced(sp.expand(T),G,*gens,order='lex'); assert sp.expand(r)==0,sp.factor(r); return Qs
NumP=lambda t: t**3-2*x0*t**2+7*x0**2*t-3*x0**3
YcP=lambda t: (t-x0)**3-6*x0**2*t
NumD=lambda t: t**3+6*x0*t**2+3*x0**2*t-19*x0**3
YcD=lambda t: t**3+9*x0*t**2+33*x0**2*t+47*x0**3
q=x**2+x0*x+x0**2
cub=x**3-3*x0*x**2-51*x0**2*x-100*x0**3
A=-30*x0**2; B=253*b
def NUMY(a,bb): return (-3*a**6 - 90*a**5*x**2 - 132*a**4*bb*x - 185*a**4*x**4 - 96*a**3*bb**2 - 80*a**3*bb*x**3 - 92*a**3*x**6 - 624*a**2*bb**2*x**2 + 264*a**2*bb*x**5 - 165*a**2*x**8 - 896*a*bb**3*x - 960*a*bb**2*x**4 - 528*a*bb*x**7 + 22*a*x**10 - 512*bb**4 - 320*bb**3*x**3 - 1776*bb**2*x**6 + 220*bb*x**9 + x**12)
def t3X(a,bb,P):
    gg=x**3+a*x+bb; return x-8*(3*x**2+a)*gg/P+64*gg**3/P**2
res={}
def mk(name,Aexpr,Bexpr,rels,gens,yfac=False):
    E=sp.together(Aexpr-Bexpr); nu,de=sp.fraction(E)
    nu=sp.expand(nu); de=sp.factor(de)
    if yfac:
        nu=sp.expand(sp.cancel(nu/y))
    qs=red(nu,rels,gens)
    res[name]=(str(nu),str(de),[str(sp.expand(z)) for z in qs])
    print(name,'deg ok; terms',len(sp.Add.make_args(nu)),[len(sp.Add.make_args(sp.expand(z))) for z in qs],'den',de)
# dual∘psi with Q atom
X=NumP(x)/(x-x0)**2
P1=3*x*(x-x0)*Q
mk('dX', NumD(X)/(9*(x*Q/(x-x0)**2)**2), t3X(0,b,P1), [Q-q,g0],(Q,x0,x,b))
mk('dY', (y*YcP(x)/(x-x0)**3)*YcD(X)/(27*(x*Q/(x-x0)**2)**3), y*NUMY(0,b)/P1**3, [Q-q,g0],(Q,x0,x,b),True)
# psi∘dual with S, Cb atoms
X=NumD(x)/(9*S**2); P2=3*S*Cb
mk('pX', NumP(X)/(Cb/(9*S**2))**2, t3X(A,B,P2), [S-(x+3*x0),Cb-cub,g0],(S,Cb,x0,x,b))
mk('pY', (y*YcD(x)/(27*S**3))*((Cb/(9*S**2))**3-6*x0**2*X)/(Cb/(9*S**2))**3, y*NUMY(A,B)/P2**3, [S-(x+3*x0),Cb-cub,g0],(S,Cb,x0,x,b),True)
res['dX']=(res['dX'][0],'9*Q**2*x**2*(x - x0)**2',res['dX'][2])
res['dY']=(res['dY'][0],'27*Q**3*x**3*(x - x0)**3',res['dY'][2])
pickle.dump(res,open('/tmp/epscratch/comp2.pkl','wb'))
