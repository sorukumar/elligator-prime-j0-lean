import sympy as sp, pickle
x,y,x1,x2,x3,l,n,x0,b=sp.symbols('x y x1 x2 x3 l n x0 b')
g0=x0**3+4*b
def P(e):
    e=sp.expand(e); return '0' if e==0 else str(e).replace('**','^')
def C(e): return '('+P(e)+')'
def F(e): return '('+str(e).replace('**','^')+')'
def red(T,G,gens):
    Q,r=sp.reduced(sp.expand(T),G,*gens,order='lex'); assert sp.expand(r)==0; return Q
res=pickle.load(open('scripts/certs.pkl','rb'))
M={}
M['psi']=dict(a=sp.Integer(0),bc=b,a2=-30*x0**2,b2=253*b,k=x0,kL='x0',
  Num=lambda t: t**3-2*x0*t**2+7*x0**2*t-3*x0**3, Dn=lambda t:(t-x0)**2,
  Yc=lambda t: (t-x0)**3-6*x0**2*t, Yd=lambda t:(t-x0)**3,
  L=-4*l**3*x0**2 - 8*l**2*n*x0 - 4*l*n**2 + 15*l*x0**3 + 24*n*x0**2,
  N=-12*l**3*x0**3 - 28*l**2*n*x0**2 - 8*l*n**2*x0 + 48*l*x0**4 - 4*n**3 + 75*n*x0**3,
  D=-4*l**2*x0**2 - 8*l*n*x0 - 4*n**2 + 3*x0**3, fX='isoX x0', fY='isoY x0',
  aL='0',bL='b',a2L='(-30 * x0 ^ 2)',b2L='(253 * b)')
M['dual']=dict(a=-30*x0**2,bc=253*b,a2=sp.Integer(0),b2=b,k=-3*x0,kL='-3 * x0',
  Num=lambda t: t**3+6*x0*t**2+3*x0**2*t-19*x0**3, Dn=lambda t:9*(t+3*x0)**2,
  Yc=lambda t: t**3+9*x0*t**2+33*x0**2*t+47*x0**3, Yd=lambda t:27*(t+3*x0)**3,
  L=-9*(-36*l**3*x0**2 + 24*l**2*n*x0 - 4*l*n**2 + 75*l*x0**3 - 24*n*x0**2),
  N=(76*l**3*x0**3 + 12*l**2*n*x0**2 - 24*l*n**2*x0 + 432*l*x0**4 + 4*n**3 - 135*n*x0**3),
  D=27*(36*l**2*x0**2 - 24*l*n*x0 + 4*n**2 + x0**3), fX='dualX x0', fY='dualY x0',
  aL='(-30 * x0 ^ 2)',bL='(253 * b)',a2L='0',b2L='b')
HDR='''  have h9 : (9 : K) ≠ 0 := by have := mul_ne_zero h3 h3; norm_num at this ⊢; exact this
  have h27 : (27 : K) ≠ 0 := by have := mul_ne_zero h9 h3; norm_num at this ⊢; exact this
'''
out=[]
Ls,Ns,Ds=sp.symbols('LL NN DD')
for nm,m in M.items():
    a,bc,k,Num,Dn,Yc,Yd,L,N,D=[m[s] for s in ['a','bc','k','Num','Dn','Yc','Yd','L','N','D']]
    a2,b2=m['a2'],m['b2']; fX,fY,kL,aL,bL,a2L,b2L=m['fX'],m['fY'],m['kL'],m['aL'],m['bL'],m['a2L'],m['b2L']
    fXn,fYn=fX.split()[0],fY.split()[0]
    r=res[nm]
    def kf(v): return ('%s - x0'%v) if nm=='psi' else ('%s + 3 * x0'%v)
    def hkv(v): return kf(v)+' ≠ 0'
    S1L = 'l ^ 2 - x2 - x3'
    def DnL(v): return f'(({kf(v)}) ^ 2)' if nm=='psi' else f'(9 * ({kf(v)}) ^ 2)'
    def YdL(v): return f'(({kf(v)}) ^ 3)' if nm=='psi' else f'(27 * ({kf(v)}) ^ 3)'
    S2K = 'l ^ 2 - x0 - x3' if nm=='psi' else 'l ^ 2 + 3 * x0 - x3'
    Lx,Nx,Dx=f'{nm}Ln x0 l n',f'{nm}Nn x0 l n',f'{nm}Dn x0 l n'
    sub={Ls:sp.Symbol(f'({Lx})'),Ns:sp.Symbol(f'({Nx})'),Ds:sp.Symbol(f'({Dx})')}
    def W(e): return '('+str(e.subs(sub)).replace('**','^')+')'
    out.append(f'''/-- Numerator of the image-line slope for `{nm}`. -/
def {nm}Ln (x0 l n : K) : K := {P(L)}
/-- Numerator of the image-line intercept for `{nm}`. -/
def {nm}Nn (x0 l n : K) : K := {P(N)}
/-- Common denominator of the image line for `{nm}`. -/
def {nm}Dn (x0 l n : K) : K := {P(D)}
''')
    # ---- curve
    Pc=(x**3+a*x+bc)*Yc(x)**2*Dn(x)**3-(Num(x)**3+a2*Num(x)*Dn(x)**2+b2*Dn(x)**3)*Yd(x)**2
    (qc,)=red(Pc,[g0],(x0,x,b))
    numc=f'y ^ 2 * {F(Yc(x)**2*Dn(x)**3)} - {F((Num(x)**3+a2*Num(x)*Dn(x)**2+b2*Dn(x)**3)*Yd(x)**2)}'
    out.append(f'''set_option maxHeartbeats 4000000 in
theorem {nm}_curve {{b x0 x y : K}} (h3 : (3 : K) ≠ 0) (hx0 : x0 ^ 3 + 4 * b = 0)
    (h : y ^ 2 = x ^ 3 + {aL} * x + {bL}) (hk : {hkv('x')}) :
    {fY} x y ^ 2 = {fX} x ^ 3 + {a2L} * {fX} x + {b2L} := by
{HDR}  have key : {fY} x y ^ 2 - ({fX} x ^ 3 + {a2L} * {fX} x + {b2L}) =
      ({numc}) / ({YdL('x')} ^ 2 * {DnL('x')} ^ 3) := by
NORMHK    unfold {fYn} {fXn}; field_simp; ring
  have hP : {numc} = 0 := by
    linear_combination {F(Yc(x)**2*Dn(x)**3)} * h + {C(qc)} * hx0
  rw [← sub_eq_zero, key, hP, zero_div]
''')
    # ---- line
    (ql,q0l)=r['line'][0]
    Pl=(l*x+n)*Yc(x)*Dn(x)*Ds - Ls*Num(x)*Yd(x) - Ns*Yd(x)*Dn(x)
    out.append(f'''set_option maxHeartbeats 4000000 in
theorem {nm}_line {{b x0 l n x : K}} (h3 : (3 : K) ≠ 0) (hx0 : x0 ^ 3 + 4 * b = 0)
    (hc : (l * x + n) ^ 2 = x ^ 3 + {aL} * x + {bL}) (hk : {hkv('x')}) (hd : {Dx} ≠ 0) :
    {fY} x (l * x + n) = {Lx} / {Dx} * {fX} x + {Nx} / {Dx} := by
{HDR}  have key : {fY} x (l * x + n) - ({Lx} / {Dx} * {fX} x + {Nx} / {Dx}) =
      {W(Pl)} / ({YdL('x')} * {DnL('x')} * {Dx}) := by
NORMHK    unfold {fYn} {fXn}; field_simp; ring
  have hP : {W(Pl)} = 0 := by
    unfold {nm}Ln {nm}Nn {nm}Dn
    linear_combination {C(-ql)} * hc + {C(q0l)} * hx0
  rw [← sub_eq_zero, key, hP, zero_div]
''')
    # ---- vieta e1, e2
    s1=l**2-x2-x3
    T1=(Num(x1)*Dn(x2)*Dn(x3)+Num(x2)*Dn(x1)*Dn(x3)+Num(x3)*Dn(x1)*Dn(x2))*Ds**2-Ls**2*Dn(x1)*Dn(x2)*Dn(x3)
    T2=(Num(x1)*Num(x2)*Dn(x3)+Num(x1)*Num(x3)*Dn(x2)+Num(x2)*Num(x3)*Dn(x1))*Ds**2-(a2*Ds**2-2*Ls*Ns)*Dn(x1)*Dn(x2)*Dn(x3)
    for tn,T,lhs,rhs in [('e1',T1,f'{fX} x1 + {fX} x2 + {fX} x3',f'({Lx} / {Dx}) ^ 2'),
                         ('e2',T2,f'{fX} x1 * {fX} x2 + {fX} x1 * {fX} x3 + {fX} x2 * {fX} x3',f'{a2L} - 2 * ({Lx} / {Dx}) * ({Nx} / {Dx})')]:
        c2,c3,c0=r[tn]
        Ts=T.subs(x1,s1)
        out.append(f'''set_option maxHeartbeats 4000000 in
theorem {nm}_{tn} {{b x0 l n x1 x2 x3 : K}} (h3 : (3 : K) ≠ 0) (hx0 : x0 ^ 3 + 4 * b = 0)
    (hc : Col {aL} {bL} x1 x2 x3 l n) (h1 : {hkv('x1')}) (h2 : {hkv('x2')}) (h3' : {hkv('x3')})
    (hd : {Dx} ≠ 0) : {lhs} = {rhs} := by
{HDR}  obtain ⟨s1, s2, s3⟩ := hc
  obtain rfl : x1 = l ^ 2 - x2 - x3 := by linear_combination s1
  have key : {lhs.replace('x1','('+S1L+')')} - ({rhs}) =
      {W(Ts)} / ({DnL('('+S1L+')')} * {DnL('x2')} * {DnL('x3')} * {Dx} ^ 2) := by
NORM123    unfold {fXn}; field_simp; ring
  have hP : {W(Ts)} = 0 := by
    simp only [{nm}Ln, {nm}Nn, {nm}Dn]
    linear_combination {C(c2)} * s2 + {C(c3)} * s3 + {C(c0)} * hx0
  rw [← sub_eq_zero, key, hP, zero_div]
''')
    # ---- D relation: D = cD * (k-x1)(k-x2)(k-x3)
    cD=r['Dfac']
    ck=k**3+a*k+bc-(l*k+n)**2
    (qd,)=red(D-cD*ck,[g0],(x0,l,n,b))
    out.append(f'''set_option maxHeartbeats 4000000 in
theorem {nm}_den {{b x0 l n x1 x2 x3 : K}} (hx0 : x0 ^ 3 + 4 * b = 0)
    (hc : Col {aL} {bL} x1 x2 x3 l n) :
    {Dx} = {F(cD)} * (({kL} - x1) * ({kL} - x2) * ({kL} - x3)) := by
  obtain ⟨s1, s2, s3⟩ := hc
  unfold {nm}Dn
  linear_combination {F(cD*k**2)} * s1 + {F(-cD*k)} * s2 + {F(cD)} * s3 + {C(qd)} * hx0
''')
    # ---- kernel
    s2k=l**2-k-x3
    F_,A2,A3,A0=r['keq']
    den_=sp.ilcm(*[sp.fraction(sp.together(c))[1] for e in (A2,A3,A0) for c in sp.Poly(e,l,n,x0,b).coeffs()] or [1])
    F_,A2,A3,A0=[sp.expand(den_*e) for e in (F_,A2,A3,A0)]
    cX2,cX3,cX0=r['kX']; cY2,cY3,cY0=r['kY']
    Sx=r['Sx']
    numY=(l*x2+n)*Yc(x2)*Yd(x3)+(l*x3+n)*Yc(x3)*Yd(x2)
    x3e=l**2-2*k
    out.append(f'''set_option maxHeartbeats 4000000 in
theorem {nm}_ker {{b x0 l n x2 x3 : K}} (h3 : (3 : K) ≠ 0) (hx00 : x0 ≠ 0)
    (hx0 : x0 ^ 3 + 4 * b = 0) (hc : Col {aL} {bL} ({kL}) x2 x3 l n) (h2 : {hkv('x2')}) :
    {hkv('x3')} ∧ {fX} x2 = {fX} x3 ∧ {fY} x2 (l * x2 + n) = -{fY} x3 (l * x3 + n) := by
{HDR}  have hne : {hkv('x3')} := by
    intro he
    obtain rfl : {kL} = x3 := by linear_combination -he
    obtain ⟨s1, s2, s3⟩ := hc
    obtain rfl : x2 = l ^ 2 - 2 * ({kL}) := by linear_combination s1
    have : {F(F_)} * (l ^ 2 - 2 * ({kL}) - ({kL})) = 0 := by
      linear_combination {C(A2)} * s2 + {C(A3)} * s3 + {C(A0)} * hx0
    rcases mul_eq_zero.mp this with h | h
    · exfalso; revert h; norm_num [hx00, h3]
    · apply h2; linear_combination h
  refine ⟨hne, ?_⟩
  obtain ⟨s1, s2, s3⟩ := hc
  obtain rfl : x2 = {S2K} := by linear_combination s1
  constructor
  · have key : {fX} ({S2K}) - {fX} x3 = ({S2K} - x3) *
        {F(Sx.subs(x2,s2k))} / ({DnL('('+S2K+')')} * {DnL('x3')}) := by
NORMK      unfold {fXn}; field_simp; ring
    have hP : {F(Sx.subs(x2,s2k))} = 0 := by
      linear_combination {C(cX2)} * s2 + {C(cX3)} * s3 + {C(cX0)} * hx0
    rw [← sub_eq_zero, key, hP, mul_zero, zero_div]
  · have key : {fY} ({S2K}) (l * ({S2K}) + n) + {fY} x3 (l * x3 + n) =
        {F(numY.subs(x2,s2k))} / ({YdL('('+S2K+')')} * {YdL('x3')}) := by
NORMK      unfold {fYn}; field_simp; ring
    have hP : {F(numY.subs(x2,s2k))} = 0 := by
      linear_combination {C(cY2)} * s2 + {C(cY3)} * s3 + {C(cY0)} * hx0
    rw [← add_eq_zero_iff_eq_neg, key, hP, zero_div]
''')
NORMS={'NORMHK':'    have hkN := hk; try ring_nf at hkN\n','NORM123':"    have h1N := h1; try ring_nf at h1N\n    have h2N := h2; try ring_nf at h2N\n    have h3'N := h3'; try ring_nf at h3'N\n",'NORMK':'      have h2N := h2; try ring_nf at h2N\n      have hneN := hne; try ring_nf at hneN\n'}
out=[o.replace('NORMHK',NORMS['NORMHK']).replace('NORM123',NORMS['NORM123']).replace('NORMK',NORMS['NORMK']) for o in out]
hdr='''/-
Copyright 2026 Saurabh Kumar.
Licensed under the Apache License, Version 2.0 (http://www.apache.org/licenses/LICENSE-2.0).
-/
module

public import ElligatorPrimeJ0.Defs
public import ElligatorPrimeJ0.VeluFramework
import Mathlib.Tactic

/-!
# Certified identities for the 3-isogeny `ψ` and its dual `ψ̂` (machine-generated)

Every identity is reduced to a polynomial one by `field_simp; ring`, and the polynomial identity is
discharged by `linear_combination` with an explicit certificate (computed by multivariate division
modulo `x0^3 + 4 b` and the Vieta relations `Col`, whose leading terms are pairwise coprime).
* `*_curve`: the map sends the curve into the target curve.
* `*_line`: a point of the line `y = ℓ x + ν` maps to the line `Y = (L/D) X + N/D`.
* `*_e1`, `*_e2`: Vieta relations for the three image abscissae.
* `*_den`: `D` is a nonzero multiple of `∏ (k - xᵢ)`.
* `*_ker`: a line through the kernel point maps to a vertical line.
-/

@[expose] public section

namespace ElligatorPrimeJ0

variable {K : Type*} [Field K]

'''
open('ElligatorPrimeJ0/IsoCerts.lean','w').write(hdr+'\n'.join(out)+'\nend ElligatorPrimeJ0\n')
print('written', sum(len(o) for o in out))
