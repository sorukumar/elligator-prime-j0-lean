import sympy as sp, time, pickle, itertools
x,y,x1,x2,x3,l,n,x0,b=sp.symbols('x y x1 x2 x3 l n x0 b')
g0=x0**3+4*b
def lean(e): return str(sp.expand(e)).replace('**','^') if e!=0 else '0'
def leanf(e): return str(e).replace('**','^')
def red(T,G,gens):
    Q,r=sp.reduced(sp.expand(T),G,*gens,order='lex'); assert sp.expand(r)==0,(sp.expand(r)); return Q
M={}
M['psi']=dict(a=sp.Integer(0),bc=b,a2=-30*x0**2,b2=253*b,k=x0,
  Num=lambda t: t**3-2*x0*t**2+7*x0**2*t-3*x0**3, Dn=lambda t:(t-x0)**2,
  Yc=lambda t: (t-x0)**3-6*x0**2*t, Yd=lambda t:(t-x0)**3,
  L=-4*l**3*x0**2 - 8*l**2*n*x0 - 4*l*n**2 + 15*l*x0**3 + 24*n*x0**2,
  N=-12*l**3*x0**3 - 28*l**2*n*x0**2 - 8*l*n**2*x0 + 48*l*x0**4 - 4*n**3 + 75*n*x0**3,
  D=-4*l**2*x0**2 - 8*l*n*x0 - 4*n**2 + 3*x0**3, fX='isoX x0', fY='isoY x0', kL='x0')
M['dual']=dict(a=-30*x0**2,bc=253*b,a2=sp.Integer(0),b2=b,k=-3*x0,
  Num=lambda t: t**3+6*x0*t**2+3*x0**2*t-19*x0**3, Dn=lambda t:9*(t+3*x0)**2,
  Yc=lambda t: t**3+9*x0*t**2+33*x0**2*t+47*x0**3, Yd=lambda t:27*(t+3*x0)**3,
  L=-9*(-36*l**3*x0**2 + 24*l**2*n*x0 - 4*l*n**2 + 75*l*x0**3 - 24*n*x0**2),
  N=(76*l**3*x0**3 + 12*l**2*n*x0**2 - 24*l*n**2*x0 + 432*l*x0**4 + 4*n**3 - 135*n*x0**3),
  D=27*(36*l**2*x0**2 - 24*l*n*x0 + 4*n**2 + x0**3), fX='dualX x0', fY='dualY x0', kL='-3 * x0')
res={}
for nm,m in M.items():
    a,bc,k,Num,Dn,Yc,Yd,L,N,D=[m[s] for s in ['a','bc','k','Num','Dn','Yc','Yd','L','N','D']]
    a2,b2=m['a2'],m['b2']
    r={}
    # sanity: L/D,N/D is the line
    c=x**3+a*x+bc-(l*x+n)**2
    P=(l*x+n)*Yc(x)*Dn(x)*D - L*Num(x)*Yd(x) - N*Yd(x)*Dn(x)
    Q=red(P,[sp.expand(c),g0],(x,x0,l,n,b)); r['line']=(Q,)
    # D vs product: D = cst * prod (k - xi)
    # vieta: x1 = l^2-x2-x3
    s1=l**2-x2-x3
    S2=s1*x2+s1*x3+x2*x3-(a-2*l*n); S3=s1*x2*x3-(n**2-bc)
    G2=sp.expand(-S2); G3=sp.expand(S3-x3*S2)
    assert sp.Poly(G2,x2).LC()==1 and sp.Poly(G3,x3).LC()==1
    T1=(Num(x1)*Dn(x2)*Dn(x3)+Num(x2)*Dn(x1)*Dn(x3)+Num(x3)*Dn(x1)*Dn(x2))*D**2-L**2*Dn(x1)*Dn(x2)*Dn(x3)
    T2=(Num(x1)*Num(x2)*Dn(x3)+Num(x1)*Num(x3)*Dn(x2)+Num(x2)*Num(x3)*Dn(x1))*D**2-(a2*D**2-2*L*N)*Dn(x1)*Dn(x2)*Dn(x3)
    for tn,T in [('e1',T1),('e2',T2)]:
        t=time.time()
        q2,q3,q0=red(T.subs(x1,s1),[G2,G3,g0],(x2,x3,x0,l,n,b))
        # in terms of S2,S3: q2*G2+q3*G3 = (-q2 - x3 q3) S2 + q3 S3
        r[tn]=(sp.expand(-q2-x3*q3),q3,q0); print(nm,tn,'ok',round(time.time()-t,1),[len(sp.Add.make_args(sp.expand(z))) for z in r[tn]])
    # D relation: D = c0 * (k-x1)(k-x2)(k-x3)
    cD=sp.simplify(D.subs(b,-x0**3/4)/((k**3+a*k+bc-(l*k+n)**2).subs(b,-x0**3/4)))
    print(nm,'D / c(k) =',cD)
    r['Dfac']=cD
    # kernel: x1 = k, x2 = l^2 - k - x3
    s2k=l**2-k-x3
    K2=sp.expand(k*s2k+k*x3+s2k*x3-(a-2*l*n)); K3=sp.expand(k*s2k*x3-(n**2-bc))
    K0=sp.expand(K3-k*K2)  # no x3
    assert sp.expand(K0.diff(x3))==0
    G2k=sp.expand(-K2); assert sp.Poly(G2k,x3).LC()==1
    K0n=sp.expand(-K0); assert sp.Poly(K0n,n).LC()==1
    numX=sp.expand(Num(x2)*Dn(x3)-Num(x3)*Dn(x2)); Sx=sp.cancel(numX/(x2-x3))
    numY=(l*x2+n)*Yc(x2)*Yd(x3)+(l*x3+n)*Yc(x3)*Yd(x2)
    for tn,T in [('kX',Sx),('kY',numY)]:
        q2,q0n,q0=red(sp.expand(T).subs(x2,s2k),[G2k,K0n,g0],(x3,n,x0,l,b))
        # G2k = -K2 ; K0n = -(K3 - k K2) = -K3 + k K2
        r[tn]=(sp.expand(-q2+k*q0n),sp.expand(-q0n),q0); print(nm,tn,'ok',[len(sp.Add.make_args(sp.expand(z))) for z in r[tn]])
    r['Sx']=Sx
    # kernel eq: x2 = k => x3 = k. x3 = l^2-2k. relations K2e,K3e (with x2=k)
    x3e=l**2-2*k
    K2e=sp.expand(k*k+2*k*x3e-(a-2*l*n)); K3e=sp.expand(k*k*x3e-(n**2-bc))
    found=None
    for F in [x0**3, 3*x0**3, x0**4, x0**6, x0**2]:
        # ansatz F*(x3e-k) = A2*K2e + A3*K3e + A0*g0 with A's polys of degree <= dg
        for dg in [2,3,4]:
            mons=[l**i*n**j*x0**kk*b**m for i in range(dg+1) for j in range(dg+1) for kk in range(dg+1) for m in range(2) if i+j+kk+m<=dg]
            cs=sp.symbols('c0:%d'%(3*len(mons)))
            A2=sum(cs[i]*mons[i] for i in range(len(mons))); A3=sum(cs[len(mons)+i]*mons[i] for i in range(len(mons)))
            A0=sum(cs[2*len(mons)+i]*mons[i] for i in range(len(mons)))
            E=sp.expand(F*(x3e-k)-A2*K2e-A3*K3e-A0*g0)
            eqs=sp.Poly(E,l,n,x0,b).coeffs()
            sol=sp.solve(eqs,cs,dict=True)
            if sol:
                s=sol[0]; sub={cc:s.get(cc,0) for cc in cs}
                found=(F,sp.expand(A2.subs(sub)),sp.expand(A3.subs(sub)),sp.expand(A0.subs(sub)))
                break
        if found: break
    print(nm,'kernel eq factor',found[0] if found else None)
    r['keq']=found
    res[nm]=r
pickle.dump(res,open('scripts/certs.pkl','wb'))
