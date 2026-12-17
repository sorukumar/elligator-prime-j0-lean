import pickle, sympy as sp
T=pickle.load(open('/tmp/epscratch/triple_cert.pkl','rb'))
Cc=pickle.load(open('/tmp/epscratch/comp_cert.pkl','rb'))
C2=pickle.load(open('/tmp/epscratch/comp2.pkl','rb'))
def L(s): return '('+str(sp.sympify(s, locals={n: sp.Symbol(n) for n in ['Q','S','Cb','PP','b','x','y','x0','a']})).replace('**','^').replace('PP','P')+')'
NUMY='(-3*a^6 - 90*a^5*x^2 - 132*a^4*b*x - 185*a^4*x^4 - 96*a^3*b^2 - 80*a^3*b*x^3 - 92*a^3*x^6 - 624*a^2*b^2*x^2 + 264*a^2*b*x^5 - 165*a^2*x^8 - 896*a*b^3*x - 960*a*b^2*x^4 - 528*a*b*x^7 + 22*a*x^10 - 512*b^4 - 320*b^3*x^3 - 1776*b^2*x^6 + 220*b*x^9 + x^12)'
NX,DX,qX=T['X']; NYv,DY,qY=T['Y']
bez=Cc['bez']
src=f'''/-
Copyright 2026 Saurabh Kumar.
Licensed under the Apache License, Version 2.0 (http://www.apache.org/licenses/LICENSE-2.0).
-/
module

public import ElligatorPrimeJ0.Isogeny
import Mathlib.Tactic

/-!
# Tripling and `ψ̂ ∘ ψ = [3]`, `ψ ∘ ψ̂ = [3]` (Theorem 7, last part)

`triple_some` computes `3 • P` on `y^2 = x^3 + a x + b` in closed form (`t3X`, `t3Yc`, with the
3-division polynomial `psi3`), following Mathlib's doubling and chord formulas. The composite
identities `dualX (isoX x) = t3X 0 b x` etc. are univariate and certified modulo `x0^3 + 4 b`
(certificates computed by `scripts/`).
-/

@[expose] public section

namespace ElligatorPrimeJ0

open WeierstrassCurve.Affine WeierstrassCurve.Affine.Point

variable {{K : Type*}} [Field K]

/-- The 3-division polynomial of `y^2 = x^3 + a x + b`. -/
def psi3 (a b x : K) : K := 3 * x ^ 4 + 6 * a * x ^ 2 + 12 * b * x - a ^ 2
/-- `x(3P)`. -/
def t3X (a b x : K) : K := x - 8 * (3 * x ^ 2 + a) * (x ^ 3 + a * x + b) / psi3 a b x +
  64 * (x ^ 3 + a * x + b) ^ 3 / psi3 a b x ^ 2
/-- `y(3P) / y`. -/
def t3Yc (a b x : K) : K := {NUMY} / psi3 a b x ^ 3

theorem eq_of_key {{A B N D : K}} (key : A - B = N / D) (hN : N = 0) : A = B := by
  rw [← sub_eq_zero, key, hN, zero_div]

theorem t3X_eq {{a b x y P : K}} (h2 : (2 : K) ≠ 0) (hy : y ≠ 0) (hP : P ≠ 0) (hc : y ^ 2 = x ^ 3 + a * x + b)
    (hPd : P = 3 * x ^ 4 + 6 * a * x ^ 2 + 12 * b * x - a ^ 2) :
    (-((3 * x ^ 2 + a) / (2 * y)) + 8 * y ^ 3 / P) ^ 2 - (-P / (4 * y ^ 2)) - 2 * x =
      x - 8 * (3 * x ^ 2 + a) * (x ^ 3 + a * x + b) / P + 64 * (x ^ 3 + a * x + b) ^ 3 / P ^ 2 :=
  have h4 : (4 : K) ≠ 0 := by have := mul_ne_zero h2 h2; norm_num at this; exact this
  eq_of_key (N := {L(NX)}) (D := {L(DX)}) (by field_simp; ring)
    (by linear_combination {L(qX[0])} * hc + {L(qX[1])} * hPd)

theorem t3Y_eq {{a b x y P : K}} (h2 : (2 : K) ≠ 0) (hy : y ≠ 0) (hP : P ≠ 0) (hc : y ^ 2 = x ^ 3 + a * x + b)
    (hPd : P = 3 * x ^ 4 + 6 * a * x ^ 2 + 12 * b * x - a ^ 2) :
    -((-((3 * x ^ 2 + a) / (2 * y)) + 8 * y ^ 3 / P) *
        ((-((3 * x ^ 2 + a) / (2 * y)) + 8 * y ^ 3 / P) ^ 2 - (-P / (4 * y ^ 2)) - 2 * x - x -
          -P / (4 * y ^ 2)) - (3 * x ^ 2 + a) / (2 * y) * (-P / (4 * y ^ 2)) - y) =
      y * ({NUMY} / P ^ 3) :=
  have h4 : (4 : K) ≠ 0 := by have := mul_ne_zero h2 h2; norm_num at this; exact this
  have h8 : (8 : K) ≠ 0 := by have := mul_ne_zero h4 h2; norm_num at this; exact this
  eq_of_key (N := {L(NYv)}) (D := {L(DY)}) (by field_simp; ring)
    (by linear_combination {L(qY[0])} * hc + {L(qY[1])} * hPd)

section Triple

variable [DecidableEq K]

theorem swc_addX (a b x1 x2 l : K) : (swc a b).addX x1 x2 l = l ^ 2 - x1 - x2 := by
  simp [swc]

theorem swc_addY (a b x1 x2 y1 l : K) :
    (swc a b).addY x1 x2 y1 l = -(l * (l ^ 2 - x1 - x2 - x1) + y1) := by
  simp only [addY, negAddY, swc_negY, swc_addX]

theorem three_nsmul_eq {{W : WeierstrassCurve.Affine K}} (P : W.Point) : 3 • P = P + P + P := by
  rw [show (3 : ℕ) = 2 + 1 from rfl, succ_nsmul, two_nsmul]

theorem triple_two_torsion {{a b x : K}} (h : (swc a b).Nonsingular x 0) :
    3 • (Point.some x 0 h : (swc a b).Point) = .some x 0 h := by
  rw [three_nsmul_eq, add_self_of_Y_eq (by rw [swc_negY, _root_.neg_zero]), zero_add]

theorem triple_some (h2 : (2 : K) ≠ 0) {{a b x y : K}} (h : (swc a b).Nonsingular x y)
    (hy : y ≠ 0) :
    (psi3 a b x = 0 → 3 • (Point.some x y h : (swc a b).Point) = 0) ∧
    (psi3 a b x ≠ 0 → ∃ h', 3 • (Point.some x y h : (swc a b).Point) =
      .some (t3X a b x) (y * t3Yc a b x) h') := by
  have hc := (swc_nonsingular_iff.mp h).1
  have h4 : (4 : K) ≠ 0 := by have := mul_ne_zero h2 h2; norm_num at this; exact this
  have hy2 : (2 : K) * y ≠ 0 := mul_ne_zero h2 hy
  have hy' : y ≠ (swc a b).negY x y := by
    rw [swc_negY]; intro h'; apply hy2; linear_combination h'
  have hl : (swc a b).slope x x y y = (3 * x ^ 2 + a) / (2 * y) := by
    rw [slope_of_Y_ne rfl hy', swc_negY]; simp only [swc]; congr 1 <;> ring
  set l := (swc a b).slope x x y y with hl_def
  set P := psi3 a b x with hP_def
  have hu : (swc a b).addX x x l - x = -P / (4 * y ^ 2) := by
    simp only [addX, swc, hl, hP_def, psi3]
    refine eq_of_key (N := -12 * x * (y ^ 2 - (x ^ 3 + a * x + b))) (D := 4 * y ^ 2)
      (by field_simp; ring) (by rw [hc]; ring)
  have hw : (swc a b).addY x x y l = -(l * ((swc a b).addX x x l - x) + y) := by
    simp only [addY, negAddY, swc_negY]
  rw [three_nsmul_eq, add_self_of_Y_ne hy']
  constructor
  · intro hP0
    rw [hP0, _root_.neg_zero, zero_div, sub_eq_zero] at hu
    apply add_of_Y_eq hu
    rw [hw, hu, swc_negY, sub_self, mul_zero, zero_add]
  · intro hP0
    have hd0 : -P / (4 * y ^ 2) ≠ 0 :=
      div_ne_zero (neg_ne_zero.mpr hP0) (mul_ne_zero h4 (pow_ne_zero 2 hy))
    have hux : (swc a b).addX x x l ≠ x := fun e => hd0 (by rw [← hu, e, sub_self])
    have H1 := nonsingular_add h h (fun hxy => hy' hxy.2)
    have H2 := nonsingular_add H1 h (fun hxy => hux hxy.1)
    set u := (swc a b).addX x x l with hu_def
    set w := (swc a b).addY x x y l with hw_def
    rw [add_of_X_ne hux]
    have hm : (swc a b).slope u x w y = -((3 * x ^ 2 + a) / (2 * y)) + 8 * y ^ 3 / P := by
      rw [slope_of_X_ne hux, hw, hu, hl]; field_simp; ring
    have hPd : P = 3 * x ^ 4 + 6 * a * x ^ 2 + 12 * b * x - a ^ 2 := rfl
    have hX := t3X_eq h2 hy hP0 hc hPd
    have hY := t3Y_eq h2 hy hP0 hc hPd
    have hu' : u = x + -P / (4 * y ^ 2) := by rw [← hu]; ring
    have eX : (swc a b).addX u x ((swc a b).slope u x w y) = t3X a b x := by
      rw [swc_addX, hm, hu', t3X, ← hX]; ring
    have eY : (swc a b).addY u x w ((swc a b).slope u x w y) = y * t3Yc a b x := by
      rw [swc_addY, hm, hw, hu', hl, t3Yc, ← hY]; ring
    exact ⟨by rw [← eX, ← eY]; exact H2, pt_congr eX eY⟩

end Triple

section Comp

theorem psi3_E {{b x0 x : K}} (hx0 : x0 ^ 3 + 4 * b = 0) :
    psi3 0 b x = 3 * x * (x - x0) * (x ^ 2 + x0 * x + x0 ^ 2) := by
  unfold psi3; linear_combination {L(Cc['fE'])} * hx0

theorem psi3_E' {{b x0 x : K}} (hx0 : x0 ^ 3 + 4 * b = 0) :
    psi3 (-30 * x0 ^ 2) (253 * b) x = 3 * (x + 3 * x0) *
      (x ^ 3 - 3 * x0 * x ^ 2 - 51 * x0 ^ 2 * x - 100 * x0 ^ 3) := by
  unfold psi3; linear_combination {L(Cc['fEp'])} * hx0

theorem isoX_add (x0 x : K) (hk : x - x0 ≠ 0) :
    isoX x0 x + 3 * x0 = x * (x ^ 2 + x0 * x + x0 ^ 2) / (x - x0) ^ 2 := by
  rw [eq_div_iff (pow_ne_zero 2 hk), add_mul, isoX, div_mul_cancel₀ _ (pow_ne_zero 2 hk)]; ring

theorem dualX_sub (h3 : (3 : K) ≠ 0) (x0 x : K) (hk : x + 3 * x0 ≠ 0) :
    dualX x0 x - x0 = (x ^ 3 - 3 * x0 * x ^ 2 - 51 * x0 ^ 2 * x - 100 * x0 ^ 3) /
      (9 * (x + 3 * x0) ^ 2) := by
  have h9 : (9 : K) ≠ 0 := by have := mul_ne_zero h3 h3; norm_num at this ⊢; exact this
  have hD : (9 : K) * (x + 3 * x0) ^ 2 ≠ 0 := mul_ne_zero h9 (pow_ne_zero 2 hk)
  rw [eq_div_iff hD, sub_mul, dualX, div_mul_cancel₀ _ hD]; ring

theorem dual_iso_X {{b x0 x : K}} (h3 : (3 : K) ≠ 0) (hx0 : x0 ^ 3 + 4 * b = 0)
    (hk : x - x0 ≠ 0) (hx : x ≠ 0) (hq : x ^ 2 + x0 * x + x0 ^ 2 ≠ 0) :
    dualX x0 (isoX x0 x) = t3X 0 b x := by
  have h9 : (9 : K) ≠ 0 := by have := mul_ne_zero h3 h3; norm_num at this ⊢; exact this
  unfold dualX t3X; rw [isoX_add x0 x hk, psi3_E hx0]; unfold isoX
  generalize hQ : x ^ 2 + x0 * x + x0 ^ 2 = Q at hq ⊢
  exact eq_of_key (N := {L(C2['dX'][0])}) (D := {L(C2['dX'][1])}) (by field_simp; ring)
    (by linear_combination {L('-('+C2['dX'][2][0]+')')} * hQ + {L(C2['dX'][2][1])} * hx0)

theorem dual_iso_Y {{b x0 x y : K}} (h3 : (3 : K) ≠ 0) (hx0 : x0 ^ 3 + 4 * b = 0)
    (hk : x - x0 ≠ 0) (hx : x ≠ 0) (hq : x ^ 2 + x0 * x + x0 ^ 2 ≠ 0) :
    dualY x0 (isoX x0 x) (isoY x0 x y) = y * t3Yc 0 b x := by
  have h9 : (9 : K) ≠ 0 := by have := mul_ne_zero h3 h3; norm_num at this ⊢; exact this
  have h27 : (27 : K) ≠ 0 := by have := mul_ne_zero h9 h3; norm_num at this ⊢; exact this
  unfold dualY t3Yc; rw [isoX_add x0 x hk, psi3_E hx0]; unfold isoX isoY
  generalize hQ : x ^ 2 + x0 * x + x0 ^ 2 = Q at hq ⊢
  exact eq_of_key (N := y * {L(C2['dY'][0])}) (D := {L(C2['dY'][1])}) (by field_simp; ring)
    (by linear_combination y * {L('-('+C2['dY'][2][0]+')')} * hQ + y * {L(C2['dY'][2][1])} * hx0)

theorem iso_dual_X {{b x0 x : K}} (h3 : (3 : K) ≠ 0) (hx0 : x0 ^ 3 + 4 * b = 0)
    (hk : x + 3 * x0 ≠ 0) (hc : x ^ 3 - 3 * x0 * x ^ 2 - 51 * x0 ^ 2 * x - 100 * x0 ^ 3 ≠ 0) :
    isoX x0 (dualX x0 x) = t3X (-30 * x0 ^ 2) (253 * b) x := by
  have h9 : (9 : K) ≠ 0 := by have := mul_ne_zero h3 h3; norm_num at this ⊢; exact this
  unfold isoX t3X; rw [dualX_sub h3 x0 x hk, psi3_E' hx0]; unfold dualX
  generalize hC : x ^ 3 - 3 * x0 * x ^ 2 - 51 * x0 ^ 2 * x - 100 * x0 ^ 3 = Cb at hc ⊢
  generalize hS : x + 3 * x0 = S at hk ⊢
  exact eq_of_key (N := {L(C2['pX'][0])}) (D := {L(C2['pX'][1])}) (by field_simp; ring)
    (by linear_combination {L('-('+C2['pX'][2][0]+')')} * hS + {L('-('+C2['pX'][2][1]+')')} * hC +
      {L(C2['pX'][2][2])} * hx0)

theorem iso_dual_Y {{b x0 x y : K}} (h3 : (3 : K) ≠ 0) (hx0 : x0 ^ 3 + 4 * b = 0)
    (hk : x + 3 * x0 ≠ 0) (hc : x ^ 3 - 3 * x0 * x ^ 2 - 51 * x0 ^ 2 * x - 100 * x0 ^ 3 ≠ 0) :
    isoY x0 (dualX x0 x) (dualY x0 x y) = y * t3Yc (-30 * x0 ^ 2) (253 * b) x := by
  have h9 : (9 : K) ≠ 0 := by have := mul_ne_zero h3 h3; norm_num at this ⊢; exact this
  have h27 : (27 : K) ≠ 0 := by have := mul_ne_zero h9 h3; norm_num at this ⊢; exact this
  unfold isoY t3Yc; rw [dualX_sub h3 x0 x hk, psi3_E' hx0]; unfold dualX dualY
  generalize hC : x ^ 3 - 3 * x0 * x ^ 2 - 51 * x0 ^ 2 * x - 100 * x0 ^ 3 = Cb at hc ⊢
  generalize hS : x + 3 * x0 = S at hk ⊢
  exact eq_of_key (N := y * {L(C2['pY'][0])}) (D := {L(C2['pY'][1])}) (by field_simp; ring)
    (by linear_combination y * {L('-('+C2['pY'][2][0]+')')} * hS +
      y * {L('-('+C2['pY'][2][1]+')')} * hC + y * {L(C2['pY'][2][2])} * hx0)

/-- A root of `g'` is not a root of the cubic factor of `ψ₃'` (Bézout). -/
theorem bezout_E' {{b x0 x : K}} (h2 : (2 : K) ≠ 0) (h3 : (3 : K) ≠ 0) (hx00 : x0 ≠ 0)
    (hx0 : x0 ^ 3 + 4 * b = 0) (hg : x ^ 3 + -30 * x0 ^ 2 * x + 253 * b = 0)
    (hc : x ^ 3 - 3 * x0 * x ^ 2 - 51 * x0 ^ 2 * x - 100 * x0 ^ 3 = 0) : False := by
  have : (2 : K) ^ 2 * 3 ^ 3 * x0 ^ 5 = 0 := by
    linear_combination (4 : K) * {L(bez[0])} * hg + 4 * {L(bez[1])} * hc - 253 * {L(bez[0])} * hx0
  exact mul_ne_zero (mul_ne_zero (pow_ne_zero 2 h2) (pow_ne_zero 3 h3)) (pow_ne_zero 5 hx00) this

end Comp

end ElligatorPrimeJ0
'''
open('ElligatorPrimeJ0/Triple.lean','w').write(src)
print(bez)
