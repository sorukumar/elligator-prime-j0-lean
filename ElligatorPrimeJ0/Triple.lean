/-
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

variable {K : Type*} [Field K]

/-- The 3-division polynomial of `y^2 = x^3 + a x + b`. -/
def psi3 (a b x : K) : K := 3 * x ^ 4 + 6 * a * x ^ 2 + 12 * b * x - a ^ 2
/-- `x(3P)`. -/
def t3X (a b x : K) : K := x - 8 * (3 * x ^ 2 + a) * (x ^ 3 + a * x + b) / psi3 a b x +
  64 * (x ^ 3 + a * x + b) ^ 3 / psi3 a b x ^ 2
/-- `y(3P) / y`. -/
def t3Yc (a b x : K) : K := (-3*a^6 - 90*a^5*x^2 - 132*a^4*b*x - 185*a^4*x^4 - 96*a^3*b^2 - 80*a^3*b*x^3 - 92*a^3*x^6 - 624*a^2*b^2*x^2 + 264*a^2*b*x^5 - 165*a^2*x^8 - 896*a*b^3*x - 960*a*b^2*x^4 - 528*a*b*x^7 + 22*a*x^10 - 512*b^4 - 320*b^3*x^3 - 1776*b^2*x^6 + 220*b*x^9 + x^12) / psi3 a b x ^ 3

theorem eq_of_key {A B N D : K} (key : A - B = N / D) (hN : N = 0) : A = B := by
  rw [← sub_eq_zero, key, hN, zero_div]

theorem t3X_eq {a b x y P : K} (h2 : (2 : K) ≠ 0) (hy : y ≠ 0) (hP : P ≠ 0) (hc : y ^ 2 = x ^ 3 + a * x + b)
    (hPd : P = 3 * x ^ 4 + 6 * a * x ^ 2 + 12 * b * x - a ^ 2) :
    (-((3 * x ^ 2 + a) / (2 * y)) + 8 * y ^ 3 / P) ^ 2 - (-P / (4 * y ^ 2)) - 2 * x =
      x - 8 * (3 * x ^ 2 + a) * (x ^ 3 + a * x + b) / P + 64 * (x ^ 3 + a * x + b) ^ 3 / P ^ 2 :=
  have h4 : (4 : K) ≠ 0 := by have := mul_ne_zero h2 h2; norm_num at this; exact this
  eq_of_key (N := (P^3 + P^2*a^2 + 6*P^2*a*x^2 + 9*P^2*x^4 - 12*P^2*x*y^2 + 32*P*a^2*x*y^2 + 32*P*a*b*y^2 + 128*P*a*x^3*y^2 - 32*P*a*y^4 + 96*P*b*x^2*y^2 + 96*P*x^5*y^2 - 96*P*x^2*y^4 - 256*a^3*x^3*y^2 - 768*a^2*b*x^2*y^2 - 768*a^2*x^5*y^2 - 768*a*b^2*x*y^2 - 1536*a*b*x^4*y^2 - 768*a*x^7*y^2 - 256*b^3*y^2 - 768*b^2*x^3*y^2 - 768*b*x^6*y^2 - 256*x^9*y^2 + 256*y^8)) (D := (4*P^2*y^2)) (by field_simp; ring)
    (by linear_combination (-12*P^2*x - 32*P*a*y^2 - 96*P*x^2*y^2 + 256*a^2*x^2*y^2 + 512*a*b*x*y^2 + 512*a*x^4*y^2 + 256*a*x*y^4 + 256*b^2*y^2 + 512*b*x^3*y^2 + 256*b*y^4 + 256*x^6*y^2 + 256*x^3*y^4 + 256*y^6) * hc + (P^2) * hPd)

theorem t3Y_eq {a b x y P : K} (h2 : (2 : K) ≠ 0) (hy : y ≠ 0) (hP : P ≠ 0) (hc : y ^ 2 = x ^ 3 + a * x + b)
    (hPd : P = 3 * x ^ 4 + 6 * a * x ^ 2 + 12 * b * x - a ^ 2) :
    -((-((3 * x ^ 2 + a) / (2 * y)) + 8 * y ^ 3 / P) *
        ((-((3 * x ^ 2 + a) / (2 * y)) + 8 * y ^ 3 / P) ^ 2 - (-P / (4 * y ^ 2)) - 2 * x - x -
          -P / (4 * y ^ 2)) - (3 * x ^ 2 + a) / (2 * y) * (-P / (4 * y ^ 2)) - y) =
      y * ((-3*a^6 - 90*a^5*x^2 - 132*a^4*b*x - 185*a^4*x^4 - 96*a^3*b^2 - 80*a^3*b*x^3 - 92*a^3*x^6 - 624*a^2*b^2*x^2 + 264*a^2*b*x^5 - 165*a^2*x^8 - 896*a*b^3*x - 960*a*b^2*x^4 - 528*a*b*x^7 + 22*a*x^10 - 512*b^4 - 320*b^3*x^3 - 1776*b^2*x^6 + 220*b*x^9 + x^12) / P ^ 3) :=
  have h4 : (4 : K) ≠ 0 := by have := mul_ne_zero h2 h2; norm_num at this; exact this
  have h8 : (8 : K) ≠ 0 := by have := mul_ne_zero h4 h2; norm_num at this; exact this
  eq_of_key (N := (P^4*a + 3*P^4*x^2 + P^3*a^3 + 9*P^3*a^2*x^2 + 27*P^3*a*x^4 - 12*P^3*a*x*y^2 + 27*P^3*x^6 - 36*P^3*x^3*y^2 - 24*P^3*y^4 - 48*P^2*a^2*y^4 - 288*P^2*a*x^2*y^4 - 432*P^2*x^4*y^4 + 192*P^2*x*y^6 + 768*P*a*y^8 + 2304*P*x^2*y^8 + 24*a^6*y^4 + 720*a^5*x^2*y^4 + 1056*a^4*b*x*y^4 + 1480*a^4*x^4*y^4 + 768*a^3*b^2*y^4 + 640*a^3*b*x^3*y^4 + 736*a^3*x^6*y^4 + 4992*a^2*b^2*x^2*y^4 - 2112*a^2*b*x^5*y^4 + 1320*a^2*x^8*y^4 + 7168*a*b^3*x*y^4 + 7680*a*b^2*x^4*y^4 + 4224*a*b*x^7*y^4 - 176*a*x^10*y^4 + 4096*b^4*y^4 + 2560*b^3*x^3*y^4 + 14208*b^2*x^6*y^4 - 1760*b*x^9*y^4 - 8*x^12*y^4 - 4096*y^12)) (D := (8*P^3*y^3)) (by field_simp; ring)
    (by linear_combination (-36*P^3*a*x - 24*P^3*b - 60*P^3*x^3 - 24*P^3*y^2 - 48*P^2*a^3*x - 48*P^2*a^2*b - 144*P^2*a^2*x^3 - 48*P^2*a^2*y^2 + 96*P^2*a*b*x^2 - 336*P^2*a*x^5 - 96*P^2*a*x^2*y^2 + 192*P^2*b^2*x - 48*P^2*b*x^4 + 192*P^2*b*x*y^2 - 240*P^2*x^7 - 240*P^2*x^4*y^2 + 192*P^2*x*y^4 + 768*P*a^4*x^3 + 2304*P*a^3*b*x^2 + 4608*P*a^3*x^5 + 768*P*a^3*x^2*y^2 + 2304*P*a^2*b^2*x + 11520*P*a^2*b*x^4 + 1536*P*a^2*b*x*y^2 + 9216*P*a^2*x^7 + 3840*P*a^2*x^4*y^2 + 768*P*a^2*x*y^4 + 768*P*a*b^3 + 9216*P*a*b^2*x^3 + 768*P*a*b^2*y^2 + 16128*P*a*b*x^6 + 6144*P*a*b*x^3*y^2 + 768*P*a*b*y^4 + 7680*P*a*x^9 + 5376*P*a*x^6*y^2 + 3072*P*a*x^3*y^4 + 768*P*a*y^6 + 2304*P*b^3*x^2 + 6912*P*b^2*x^5 + 2304*P*b^2*x^2*y^2 + 6912*P*b*x^8 + 4608*P*b*x^5*y^2 + 2304*P*b*x^2*y^4 + 2304*P*x^11 + 2304*P*x^8*y^2 + 2304*P*x^5*y^4 + 2304*P*x^2*y^6 + 24*a^7*x + 24*a^6*b + 744*a^6*x^3 + 24*a^6*y^2 + 1776*a^5*b*x^2 - 1896*a^5*x^5 + 720*a^5*x^2*y^2 + 1824*a^4*b^2*x - 17304*a^4*b*x^4 + 1056*a^4*b*x*y^2 - 18264*a^4*x^7 - 2616*a^4*x^4*y^2 + 768*a^3*b^3 - 34560*a^3*b^2*x^3 + 768*a^3*b^2*y^2 - 82656*a^3*b*x^6 - 15744*a^3*b*x^3*y^2 - 38904*a^3*x^9 - 15648*a^3*x^6*y^2 - 4096*a^3*x^3*y^4 - 28800*a^2*b^3*x^2 - 112320*a^2*b^2*x^5 - 19584*a^2*b^2*x^2*y^2 - 119448*a^2*b*x^8 - 51264*a^2*b*x^5*y^2 - 12288*a^2*b*x^2*y^4 - 39816*a^2*x^11 - 23256*a^2*x^8*y^2 - 12288*a^2*x^5*y^4 - 4096*a^2*x^2*y^6 - 9216*a*b^4*x - 64512*a*b^3*x^4 - 9216*a*b^3*x*y^2 - 96768*a*b^2*x^7 - 41472*a*b^2*x^4*y^2 - 12288*a*b^2*x*y^4 - 79632*a*b*x^10 - 44928*a*b*x^7*y^2 - 24576*a*b*x^4*y^4 - 8192*a*b*x*y^6 - 20664*a*x^13 - 16560*a*x^10*y^2 - 12288*a*x^7*y^4 - 8192*a*x^4*y^6 - 4096*a*x*y^8 - 13824*b^4*x^3 - 24192*b^3*x^6 - 13824*b^3*x^3*y^2 - 4096*b^3*y^4 - 28512*b^2*x^9 - 10368*b^2*x^6*y^2 - 12288*b^2*x^3*y^4 - 4096*b^2*y^6 - 22248*b*x^12 - 18144*b*x^9*y^2 - 12288*b*x^6*y^4 - 8192*b*x^3*y^6 - 4096*b*y^8 - 4104*x^15 - 4104*x^12*y^2 - 4096*x^9*y^4 - 4096*x^6*y^6 - 4096*x^3*y^8 - 4096*y^10) * hc + (P^3*a + 3*P^3*x^2 - 24*P^2*a^2*x^2 - 48*P^2*a*b*x - 48*P^2*a*x^4 - 24*P^2*b^2 - 48*P^2*b*x^3 - 24*P^2*x^6 - 24*P*a^4*x^2 - 48*P*a^3*b*x - 288*P*a^3*x^4 - 24*P*a^2*b^2 - 624*P*a^2*b*x^3 - 816*P*a^2*x^6 - 432*P*a*b^2*x^2 - 1296*P*a*b*x^5 - 864*P*a*x^8 - 96*P*b^3*x - 504*P*b^2*x^4 - 720*P*b*x^7 - 312*P*x^10 + 24*a^6*x^2 + 48*a^5*b*x + 912*a^5*x^4 + 24*a^4*b^2 + 3120*a^4*b*x^3 + 4392*a^4*x^6 + 4320*a^3*b^2*x^2 + 12384*a^3*b*x^5 + 8928*a^3*x^8 + 2880*a^2*b^3*x + 13392*a^2*b^2*x^4 + 18144*a^2*b*x^7 + 9576*a^2*x^10 + 768*a*b^4 + 6528*a*b^3*x^3 + 12384*a*b^2*x^6 + 12144*a*b*x^9 + 5520*a*x^12 + 1152*b^4*x^2 + 2880*b^3*x^5 + 3672*b^2*x^8 + 3312*b*x^11 + 1368*x^14) * hPd)

section Triple

theorem swc_addX (a b x1 x2 l : K) : (swc a b).addX x1 x2 l = l ^ 2 - x1 - x2 := by
  simp [swc]

theorem swc_addY (a b x1 x2 y1 l : K) :
    (swc a b).addY x1 x2 y1 l = -(l * (l ^ 2 - x1 - x2 - x1) + y1) := by
  simp only [addY, negAddY, swc_negY, swc_addX]

variable [DecidableEq K]

theorem three_nsmul_eq {W : WeierstrassCurve.Affine K} (P : W.Point) : 3 • P = P + P + P := by
  rw [show (3 : ℕ) = 2 + 1 from rfl, succ_nsmul, two_nsmul]

theorem triple_two_torsion {a b x : K} (h : (swc a b).Nonsingular x 0) :
    3 • (Point.some x 0 h : (swc a b).Point) = .some x 0 h := by
  rw [three_nsmul_eq, add_self_of_Y_eq (by rw [swc_negY, _root_.neg_zero]), zero_add]

theorem triple_some (h2 : (2 : K) ≠ 0) {a b x y : K} (h : (swc a b).Nonsingular x y)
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

theorem psi3_E {b x0 x : K} (hx0 : x0 ^ 3 + 4 * b = 0) :
    psi3 0 b x = 3 * x * (x - x0) * (x ^ 2 + x0 * x + x0 ^ 2) := by
  unfold psi3; linear_combination (3*x) * hx0

theorem psi3_E' {b x0 x : K} (hx0 : x0 ^ 3 + 4 * b = 0) :
    psi3 (-30 * x0 ^ 2) (253 * b) x = 3 * (x + 3 * x0) *
      (x ^ 3 - 3 * x0 * x ^ 2 - 51 * x0 ^ 2 * x - 100 * x0 ^ 3) := by
  unfold psi3; linear_combination (759*x) * hx0

theorem isoX_add (x0 x : K) (hk : x - x0 ≠ 0) :
    isoX x0 x + 3 * x0 = x * (x ^ 2 + x0 * x + x0 ^ 2) / (x - x0) ^ 2 := by
  rw [eq_div_iff (pow_ne_zero 2 hk), add_mul, isoX, div_mul_cancel₀ _ (pow_ne_zero 2 hk)]; ring

theorem dualX_sub (h3 : (3 : K) ≠ 0) (x0 x : K) (hk : x + 3 * x0 ≠ 0) :
    dualX x0 x - x0 = (x ^ 3 - 3 * x0 * x ^ 2 - 51 * x0 ^ 2 * x - 100 * x0 ^ 3) /
      (9 * (x + 3 * x0) ^ 2) := by
  have h9 : (9 : K) ≠ 0 := by have := mul_ne_zero h3 h3; norm_num at this ⊢; exact this
  have hD : (9 : K) * (x + 3 * x0) ^ 2 ≠ 0 := mul_ne_zero h9 (pow_ne_zero 2 hk)
  rw [eq_div_iff hD, sub_mul, dualX, div_mul_cancel₀ _ hD]; ring

theorem dual_iso_X {b x0 x : K} (h3 : (3 : K) ≠ 0) (hx0 : x0 ^ 3 + 4 * b = 0)
    (hk : x - x0 ≠ 0) (hx : x ≠ 0) (hq : x ^ 2 + x0 * x + x0 ^ 2 ≠ 0) :
    dualX x0 (isoX x0 x) = t3X 0 b x := by
  have h9 : (9 : K) ≠ 0 := by have := mul_ne_zero h3 h3; norm_num at this ⊢; exact this
  unfold dualX t3X; rw [isoX_add x0 x hk, psi3_E hx0]; unfold isoX
  generalize hQ : x ^ 2 + x0 * x + x0 ^ 2 = Q at hq ⊢
  exact eq_of_key (N := (-9*Q^2*x^5 + 18*Q^2*x^4*x0 - 9*Q^2*x^3*x0^2 + 72*Q*b*x^4 - 72*Q*b*x^3*x0 + 72*Q*x^7 - 72*Q*x^6*x0 - 64*b^3 - 192*b^2*x^3 - 192*b*x^6 - 63*x^9 + 24*x^6*x0^3 + 3*x^3*x0^6 - x0^9)) (D := (9*Q^2*x^2*(x - x0)^2)) (by field_simp; ring)
    (by linear_combination (9*Q*x^5 - 18*Q*x^4*x0 + 9*Q*x^3*x0^2 - 72*b*x^4 + 72*b*x^3*x0 - 63*x^7 + 63*x^6*x0 - 9*x^4*x0^3 + 9*x^3*x0^4) * hQ + (-16*b^2 - 48*b*x^3 + 4*b*x0^3 - 30*x^6 - 6*x^3*x0^3 - x0^6) * hx0)

theorem dual_iso_Y {b x0 x y : K} (h3 : (3 : K) ≠ 0) (hx0 : x0 ^ 3 + 4 * b = 0)
    (hk : x - x0 ≠ 0) (hx : x ≠ 0) (hq : x ^ 2 + x0 * x + x0 ^ 2 ≠ 0) :
    dualY x0 (isoX x0 x) (isoY x0 x y) = y * t3Yc 0 b x := by
  have h9 : (9 : K) ≠ 0 := by have := mul_ne_zero h3 h3; norm_num at this ⊢; exact this
  have h27 : (27 : K) ≠ 0 := by have := mul_ne_zero h9 h3; norm_num at this ⊢; exact this
  unfold dualY t3Yc; rw [isoX_add x0 x hk, psi3_E hx0]; unfold isoX isoY
  generalize hQ : x ^ 2 + x0 * x + x0 ^ 2 = Q at hq ⊢
  exact eq_of_key (N := y * (512*b^4 + 320*b^3*x^3 + 1776*b^2*x^6 - 220*b*x^9 - 55*x^9*x0^3 - 111*x^6*x0^6 + 5*x^3*x0^9 - 2*x0^12)) (D := (27*Q^3*x^3*(x - x0)^3)) (by field_simp; ring)
    (by linear_combination y * (0) * hQ + y * (128*b^3 + 80*b^2*x^3 - 32*b^2*x0^3 + 444*b*x^6 - 20*b*x^3*x0^3 + 8*b*x0^6 - 55*x^9 - 111*x^6*x0^3 + 5*x^3*x0^6 - 2*x0^9) * hx0)

theorem iso_dual_X {b x0 x : K} (h3 : (3 : K) ≠ 0) (hx0 : x0 ^ 3 + 4 * b = 0)
    (hk : x + 3 * x0 ≠ 0) (hc : x ^ 3 - 3 * x0 * x ^ 2 - 51 * x0 ^ 2 * x - 100 * x0 ^ 3 ≠ 0) :
    isoX x0 (dualX x0 x) = t3X (-30 * x0 ^ 2) (253 * b) x := by
  have h9 : (9 : K) ≠ 0 := by have := mul_ne_zero h3 h3; norm_num at this ⊢; exact this
  unfold isoX t3X; rw [dualX_sub h3 x0 x hk, psi3_E' hx0]; unfold dualX
  generalize hC : x ^ 3 - 3 * x0 * x ^ 2 - 51 * x0 ^ 2 * x - 100 * x0 ^ 3 = Cb at hc ⊢
  generalize hS : x + 3 * x0 = S at hk ⊢
  exact eq_of_key (N := (-9*Cb^2*S^2*x + 18216*Cb*S*b*x^2 - 182160*Cb*S*b*x0^2 + 72*Cb*S*x^5 - 2880*Cb*S*x^3*x0^2 + 21600*Cb*S*x*x0^4 - 2187*S^6*x0^3 + 567*S^4*x^3*x0^2 + 3402*S^4*x^2*x0^3 + 1701*S^4*x*x0^4 - 10773*S^4*x0^5 - 18*S^2*x^6*x0 - 216*S^2*x^5*x0^2 - 756*S^2*x^4*x0^3 + 36*S^2*x^3*x0^4 + 3942*S^2*x^2*x0^5 + 2052*S^2*x*x0^6 - 6498*S^2*x0^7 - 1036433728*b^3 - 12289728*b^2*x^3 + 368691840*b^2*x*x0^2 - 48576*b*x^6 + 2914560*b*x^4*x0^2 - 43718400*b*x^2*x0^4 - 63*x^9 + 18*x^8*x0 + 5877*x^7*x0^2 + 267*x^6*x0^3 - 173133*x^5*x0^4 - 2232*x^4*x0^5 + 1727058*x^3*x0^6 + 5985*x^2*x0^7 + 3249*x*x0^8 - 6859*x0^9)) (D := (9*Cb^2*S^2)) (by field_simp; ring)
    (by linear_combination (9*Cb^2*S*x + 9*Cb^2*x^2 + 27*Cb^2*x*x0 - 18216*Cb*b*x^2 + 182160*Cb*b*x0^2 - 72*Cb*x^5 + 2880*Cb*x^3*x0^2 - 21600*Cb*x*x0^4 + 2187*S^5*x0^3 + 2187*S^4*x*x0^3 + 6561*S^4*x0^4 - 567*S^3*x^3*x0^2 - 1215*S^3*x^2*x0^3 + 11421*S^3*x*x0^4 + 30456*S^3*x0^5 - 567*S^2*x^4*x0^2 - 2916*S^2*x^3*x0^3 + 7776*S^2*x^2*x0^4 + 64719*S^2*x*x0^5 + 91368*S^2*x0^6 + 18*S*x^6*x0 - 351*S*x^5*x0^2 - 3861*S*x^4*x0^3 - 1008*S*x^3*x0^4 + 84105*S*x^2*x0^5 + 283473*S*x*x0^6 + 280602*S*x0^7 + 18*x^7*x0 - 297*x^6*x0^2 - 4914*x^5*x0^3 - 12591*x^4*x0^4 + 81081*x^3*x0^5 + 535788*x^2*x0^6 + 1131021*x*x0^7 + 841806*x0^8) * hS + (9*Cb*x^3 + 54*Cb*x^2*x0 + 81*Cb*x*x0^2 - 18216*b*x^3 - 54648*b*x^2*x0 + 182160*b*x*x0^2 + 546480*b*x0^3 - 63*x^6 - 189*x^5*x0 + 2340*x^4*x0^2 + 4743*x^3*x0^3 - 31131*x^2*x0^4 - 72900*x*x0^5) * hC +
      (-259108432*b^2 - 3072432*b*x^3 + 92172960*b*x*x0^2 + 64777108*b*x0^3 - 7590*x^6 + 409860*x^4*x0^2 - 384054*x^3*x0^3 - 9563400*x^2*x0^4 - 11521620*x*x0^5 - 2532277*x0^6) * hx0)

theorem iso_dual_Y {b x0 x y : K} (h3 : (3 : K) ≠ 0) (hx0 : x0 ^ 3 + 4 * b = 0)
    (hk : x + 3 * x0 ≠ 0) (hc : x ^ 3 - 3 * x0 * x ^ 2 - 51 * x0 ^ 2 * x - 100 * x0 ^ 3 ≠ 0) :
    isoY x0 (dualX x0 x) (dualY x0 x y) = y * t3Yc (-30 * x0 ^ 2) (253 * b) x := by
  have h9 : (9 : K) ≠ 0 := by have := mul_ne_zero h3 h3; norm_num at this ⊢; exact this
  have h27 : (27 : K) ≠ 0 := by have := mul_ne_zero h9 h3; norm_num at this ⊢; exact this
  unfold isoY t3Yc; rw [dualX_sub h3 x0 x hk, psi3_E' hx0]; unfold dualX dualY
  generalize hC : x ^ 3 - 3 * x0 * x ^ 2 - 51 * x0 ^ 2 * x - 100 * x0 ^ 3 = Cb at hc ⊢
  generalize hS : x + 3 * x0 = S at hk ⊢
  exact eq_of_key (N := y * (Cb^3*x^3 + 9*Cb^3*x^2*x0 + 33*Cb^3*x*x0^2 + 47*Cb^3*x0^3 - 486*S^4*x^6*x0^2 - 7290*S^4*x^5*x0^3 - 43740*S^4*x^4*x0^4 - 122958*S^4*x^3*x0^5 - 102060*S^4*x^2*x0^6 + 236196*S^4*x*x0^7 + 433998*S^4*x0^8 + 2097741865472*b^4 + 5182168640*b^3*x^3 - 435302165760*b^3*x*x0^2 + 113679984*b^2*x^6 - 1843459200*b^2*x^4*x0^2 + 35947454400*b^2*x^2*x0^4 - 165911328000*b^2*x0^6 - 55660*b*x^9 - 4007520*b*x^7*x0^2 - 60112800*b*x^5*x0^4 - 546480000*b*x^3*x0^6 + 27050760000*b*x*x0^8 - x^12 + 660*x^10*x0^2 + 148500*x^8*x0^4 - 2484000*x^6*x0^6 + 149850000*x^4*x0^8 - 2187000000*x^2*x0^10 + 2187000000*x0^12)) (D := (27*Cb^3*S^3)) (by field_simp; ring)
    (by linear_combination y * (486*S^3*x^6*x0^2 + 7290*S^3*x^5*x0^3 + 43740*S^3*x^4*x0^4 + 122958*S^3*x^3*x0^5 + 102060*S^3*x^2*x0^6 - 236196*S^3*x*x0^7 - 433998*S^3*x0^8 + 486*S^2*x^7*x0^2 + 8748*S^2*x^6*x0^3 + 65610*S^2*x^5*x0^4 + 254178*S^2*x^4*x0^5 + 470934*S^2*x^3*x0^6 + 69984*S^2*x^2*x0^7 - 1142586*S^2*x*x0^8 - 1301994*S^2*x0^9 + 486*S*x^8*x0^2 + 10206*S*x^7*x0^3 + 91854*S*x^6*x0^4 + 451008*S*x^5*x0^5 + 1233468*S*x^4*x0^6 + 1482786*S*x^3*x0^7 - 932634*S*x^2*x0^8 - 4729752*S*x*x0^9 - 3905982*S*x0^10 + 486*x^9*x0^2 + 11664*x^8*x0^3 + 122472*x^7*x0^4 + 726570*x^6*x0^5 + 2586492*x^5*x0^6 + 5183190*x^4*x0^7 + 3515724*x^3*x0^8 - 7527654*x^2*x0^9 - 18095238*x*x0^10 - 11717946*x0^11) * hS +
      y * (-Cb^2*x^3 - 9*Cb^2*x^2*x0 - 33*Cb^2*x*x0^2 - 47*Cb^2*x0^3 - Cb*x^6 - 6*Cb*x^5*x0 + 45*Cb*x^4*x0^2 + 611*Cb*x^3*x0^3 + 2724*Cb*x^2*x0^4 + 5697*Cb*x*x0^5 + 4700*Cb*x0^6 - x^9 - 3*x^8*x0 + 114*x^7*x0^2 + 882*x^6*x0^3 - 804*x^5*x0^4 - 38136*x^4*x0^5 - 212415*x^3*x0^6 - 577047*x^2*x0^7 - 809400*x*x0^8 - 470000*x0^9) * hC + y * (524435466368*b^3 + 1295542160*b^2*x^3 - 108825541440*b^2*x*x0^2 - 131108866592*b^2*x0^3 + 28419996*b*x^6 - 460864800*b*x^4*x0^2 - 323885540*b*x^3*x0^3 + 8986863600*b*x^2*x0^4 + 27206385360*b*x*x0^5 - 8700615352*b*x0^6 - 13915*x^9 - 1001880*x^7*x0^2 - 7104999*x^6*x0^3 - 15028200*x^5*x0^4 + 115216200*x^4*x0^5 - 55648615*x^3*x0^6 - 2246715900*x^2*x0^7 - 38906340*x*x0^8 + 2175153838*x0^9) * hx0)

/-- A root of `g'` is not a root of the cubic factor of `ψ₃'` (Bézout). -/
theorem bezout_E' {b x0 x : K} (h2 : (2 : K) ≠ 0) (h3 : (3 : K) ≠ 0) (hx00 : x0 ≠ 0)
    (hx0 : x0 ^ 3 + 4 * b = 0) (hg : x ^ 3 + -30 * x0 ^ 2 * x + 253 * b = 0)
    (hc : x ^ 3 - 3 * x0 * x ^ 2 - 51 * x0 ^ 2 * x - 100 * x0 ^ 3 = 0) : False := by
  have : (2 : K) ^ 2 * 3 ^ 3 * x0 ^ 5 = 0 := by
    linear_combination (4 : K) * (48*x^2 - 304*x*x0 - 1436*x0^2) * hg + 4 * (-48*x^2 + 160*x*x0 + 908*x0^2) * hc - 253 * (48*x^2 - 304*x*x0 - 1436*x0^2) * hx0
  exact mul_ne_zero (mul_ne_zero (pow_ne_zero 2 h2) (pow_ne_zero 3 h3)) (pow_ne_zero 5 hx00) this

end Comp

end ElligatorPrimeJ0
