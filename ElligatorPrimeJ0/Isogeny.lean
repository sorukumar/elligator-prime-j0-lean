/-
Copyright 2026 Saurabh Kumar.
Licensed under the Apache License, Version 2.0 (http://www.apache.org/licenses/LICENSE-2.0).
-/
module

public import ElligatorPrimeJ0.Defs
public import ElligatorPrimeJ0.VeluFramework
public import ElligatorPrimeJ0.IsoCerts
import Mathlib.Tactic

/-!
# The closed-form CM 3-isogeny `ψ` and its dual (Theorem 7, homomorphism part)

Discriminant and invariants of `E' : y^2 = x^3 - 30 x0^2 x + 253 b`, evaluation and kernels of
`ψ` and `ψ̂`, and additivity of both maps via `additive_of_lines` and the certificates of
`IsoCerts`.
-/

@[expose] public section

namespace ElligatorPrimeJ0

open WeierstrassCurve.Affine WeierstrassCurve.Affine.Point

variable {K : Type*} [Field K]

theorem prime_cast_ne_zero {p : ℕ} (hp : p.Prime) (h : ringChar K ≠ p) : (p : K) ≠ 0 := by
  intro h0
  have := (ringChar.spec K p).mp h0
  rcases (Nat.dvd_prime hp).mp this with h1 | h1
  · exact one_ne_zero (by exact_mod_cast (ringChar.spec K 1).mpr (by rw [h1]) : (1 : K) = 0)
  · exact h h1

theorem char_facts (hK : ringChar K ∉ ({2, 3, 5, 11, 23} : Finset ℕ)) :
    (2 : K) ≠ 0 ∧ (3 : K) ≠ 0 ∧ (5 : K) ≠ 0 ∧ (11 : K) ≠ 0 ∧ (23 : K) ≠ 0 := by
  have f : ∀ p : ℕ, p.Prime → p ∈ ({2, 3, 5, 11, 23} : Finset ℕ) → (p : K) ≠ 0 :=
    fun p hp hm => prime_cast_ne_zero hp (fun h => hK (h ▸ hm))
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact_mod_cast f 2 (by norm_num) (by simp)
  · exact_mod_cast f 3 (by norm_num) (by simp)
  · exact_mod_cast f 5 (by norm_num) (by simp)
  · exact_mod_cast f 11 (by norm_num) (by simp)
  · exact_mod_cast f 23 (by norm_num) (by simp)

theorem swc_Δ (a b : K) : (swc a b).Δ = -16 * (4 * a ^ 3 + 27 * b ^ 2) := by
  simp only [WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆,
    WeierstrassCurve.b₈, swc]; ring

theorem swc_c₄ (a b : K) : (swc a b).c₄ = -48 * a := by
  simp only [WeierstrassCurve.c₄, WeierstrassCurve.b₂, WeierstrassCurve.b₄, swc]; ring

theorem swc_c₆ (a b : K) : (swc a b).c₆ = -864 * b := by
  simp only [WeierstrassCurve.c₆, WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆,
    swc]; ring

theorem iso_invariants (hK : ringChar K ∉ ({2, 3, 5, 11, 23} : Finset ℕ)) {b x0 : K} (hb : b ≠ 0)
    (hx0 : x0 ^ 3 = -4 * b) :
    let E := swc (-30 * x0 ^ 2) (253 * b)
    E.Δ = -16 * 243 * b ^ 2 ∧ E.Δ ≠ 0 ∧ E.c₄ ^ 3 = -12288000 * E.Δ ∧ E.c₄ ≠ 0 ∧ E.c₆ ≠ 0 := by
  intro E
  obtain ⟨h2, h3, h5, h11, h23⟩ := char_facts hK
  have hx6 : x0 ^ 6 = 16 * b ^ 2 := by
    have : x0 ^ 6 = (x0 ^ 3) ^ 2 := by ring
    rw [this, hx0]; ring
  have hx00 : x0 ≠ 0 := by
    rintro rfl
    have : (2 : K) * 2 * b = 0 := by linear_combination hx0
    exact hb ((mul_eq_zero.mp this).resolve_left (mul_ne_zero h2 h2))
  have hΔ : E.Δ = -16 * 243 * b ^ 2 := by
    simp only [E, swc_Δ]; linear_combination 1728000 * hx6
  refine ⟨hΔ, ?_, ?_, ?_, ?_⟩
  · rw [hΔ]
    have : (-16 * 243 : K) = -(2 ^ 4 * 3 ^ 5) := by norm_num
    rw [this]
    exact mul_ne_zero (neg_ne_zero.mpr (mul_ne_zero (pow_ne_zero _ h2) (pow_ne_zero _ h3)))
      (pow_ne_zero _ hb)
  · rw [hΔ]; simp only [E, swc_c₄]; linear_combination 2985984000 * hx6
  · simp only [E, swc_c₄]
    have : (-48 * (-30 * x0 ^ 2) : K) = 2 ^ 5 * 3 ^ 2 * 5 * x0 ^ 2 := by ring
    rw [this]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (pow_ne_zero _ h2) (pow_ne_zero _ h3)) h5)
      (pow_ne_zero _ hx00)
  · simp only [E, swc_c₆]
    have : (-864 * (253 * b) : K) = -(2 ^ 5 * 3 ^ 3 * 11 * 23 * b) := by ring
    rw [this]
    exact neg_ne_zero.mpr (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (pow_ne_zero _ h2)
      (pow_ne_zero _ h3)) h11) h23) hb)

section Maps

/-- Shared hypotheses unpacked. -/
theorem iso_setup (h2 : (2 : K) ≠ 0) (h3 : (3 : K) ≠ 0) {b x0 : K} (hb : b ≠ 0)
    (hx0 : x0 ^ 3 = -4 * b) :
    x0 ^ 3 + 4 * b = 0 ∧ x0 ≠ 0 ∧
    (∀ X Y : K, Y ^ 2 = X ^ 3 + -30 * x0 ^ 2 * X + 253 * b →
      (swc (-30 * x0 ^ 2) (253 * b)).Nonsingular X Y) ∧
    (∀ X Y : K, Y ^ 2 = X ^ 3 + 0 * X + b → (swc 0 b).Nonsingular X Y) := by
  have hx0' : x0 ^ 3 + 4 * b = 0 := by linear_combination hx0
  have hx00 : x0 ≠ 0 := by
    rintro rfl
    have : (2 : K) * 2 * b = 0 := by linear_combination hx0
    exact hb ((mul_eq_zero.mp this).resolve_left (mul_ne_zero h2 h2))
  have hx6 : x0 ^ 6 = 16 * b ^ 2 := by
    have : x0 ^ 6 = (x0 ^ 3) ^ 2 := by ring
    rw [this, hx0]; ring
  have h4 : (2 : K) ^ 4 * 3 ^ 5 ≠ 0 := mul_ne_zero (pow_ne_zero _ h2) (pow_ne_zero _ h3)
  have hΔ' : (swc (-30 * x0 ^ 2) (253 * b)).Δ ≠ 0 := by
    rw [swc_Δ]; intro h; apply mul_ne_zero h4 (pow_ne_zero 2 hb)
    linear_combination (-1 : K) * h + 1728000 * hx6
  have hΔ : (swc 0 b).Δ ≠ 0 := by
    rw [swc_Δ]; intro h
    apply mul_ne_zero (mul_ne_zero (pow_ne_zero 4 h2) (pow_ne_zero 3 h3)) (pow_ne_zero 2 hb)
    linear_combination (-1 : K) * h
  exact ⟨hx0', hx00, fun X Y h => (equation_iff_nonsingular_of_Δ_ne_zero hΔ').mp
    (swc_equation.mpr h), fun X Y h => (equation_iff_nonsingular_of_Δ_ne_zero hΔ).mp
    (swc_equation.mpr h)⟩

theorem isoPt_eval (h2 : (2 : K) ≠ 0) (h3 : (3 : K) ≠ 0) {b x0 : K} (hb : b ≠ 0)
    (hx0 : x0 ^ 3 = -4 * b) :
    (∀ x y h, x ≠ x0 → ∃ h', isoPt b x0 (.some x y h) = .some (isoX x0 x) (isoY x0 x y) h') ∧
    (∀ y h, isoPt b x0 (.some x0 y h) = 0) := by
  obtain ⟨hx0', -, hns', -⟩ := iso_setup h2 h3 hb hx0
  refine ⟨fun x y h hx => ?_, fun y h => ?_⟩
  · have hn := hns' _ _ (psi_curve h3 hx0' (swc_equation.mp h.1) (sub_ne_zero.mpr hx))
    exact ⟨hn, by rw [isoPt]; exact dite_eq_left ⟨hx, hn⟩⟩
  · rw [isoPt]; exact dite_eq_right (fun h' => h'.1 rfl)

theorem dualPt_eval (h2 : (2 : K) ≠ 0) (h3 : (3 : K) ≠ 0) {b x0 : K} (hb : b ≠ 0)
    (hx0 : x0 ^ 3 = -4 * b) :
    (∀ x y h, x ≠ -3 * x0 →
      ∃ h', dualPt b x0 (.some x y h) = .some (dualX x0 x) (dualY x0 x y) h') ∧
    (∀ y h, dualPt b x0 (.some (-3 * x0) y h) = 0) := by
  obtain ⟨hx0', -, -, hns⟩ := iso_setup h2 h3 hb hx0
  refine ⟨fun x y h hx => ?_, fun y h => ?_⟩
  · have hk : x + 3 * x0 ≠ 0 := fun h' => hx (by linear_combination h')
    have hn := hns _ _ (dual_curve h3 hx0' (swc_equation.mp h.1) hk)
    exact ⟨hn, by rw [dualPt]; exact dite_eq_left ⟨hx, hn⟩⟩
  · rw [dualPt]; exact dite_eq_right (fun h' => h'.1 rfl)

variable [DecidableEq K]

theorem isoPt_add (h2 : (2 : K) ≠ 0) (h3 : (3 : K) ≠ 0) {b x0 : K} (hb : b ≠ 0)
    (hx0 : x0 ^ 3 = -4 * b) : ∀ P Q, isoPt b x0 (P + Q) = isoPt b x0 P + isoPt b x0 Q := by
  obtain ⟨hx0', hx00, hns', -⟩ := iso_setup h2 h3 hb hx0
  obtain ⟨hFs, hFk⟩ := isoPt_eval h2 h3 hb hx0
  have h4 : (4 : K) ≠ 0 := by have := mul_ne_zero h2 h2; norm_num at this; exact this
  refine additive_of_lines h2 (isoX x0) (isoY x0) (isoPt b x0) rfl hFk hFs hns'
    (fun x y => by unfold isoY; ring) ?_ ?_
  · intro x1 x2 x3 l n hc hk1 hk2 hk3
    have hd : psiDn x0 l n ≠ 0 := by
      rw [psi_den hx0' hc]
      exact mul_ne_zero h4 (mul_ne_zero (mul_ne_zero (sub_ne_zero.mpr (Ne.symm hk1))
        (sub_ne_zero.mpr (Ne.symm hk2))) (sub_ne_zero.mpr (Ne.symm hk3)))
    have e1 := psi_e1 h3 hx0' hc (sub_ne_zero.mpr hk1) (sub_ne_zero.mpr hk2)
      (sub_ne_zero.mpr hk3) hd
    have e2 := psi_e2 h3 hx0' hc (sub_ne_zero.mpr hk1) (sub_ne_zero.mpr hk2)
      (sub_ne_zero.mpr hk3) hd
    have l1 := psi_line h3 hx0' hc.onCurve (sub_ne_zero.mpr hk1) hd
    have l2 := psi_line h3 hx0' hc.swap.onCurve (sub_ne_zero.mpr hk2) hd
    have l3 := psi_line h3 hx0' hc.rot.rot.onCurve (sub_ne_zero.mpr hk3) hd
    have c1 := psi_curve h3 hx0' hc.onCurve (sub_ne_zero.mpr hk1)
    rw [l1] at c1
    refine ⟨_, _, ⟨e1, e2, ?_⟩, l1, l2, l3⟩
    set L := psiLn x0 l n / psiDn x0 l n
    set N := psiNn x0 l n / psiDn x0 l n
    linear_combination (-(isoX x0 x1) ^ 2) * e1 + isoX x0 x1 * e2 - c1
  · intro x2 x3 l n hc hk2
    obtain ⟨a1, a2, a3⟩ := psi_ker h3 hx00 hx0' hc (sub_ne_zero.mpr hk2)
    exact ⟨fun h => a1 (sub_eq_zero.mpr h), a2, a3⟩

theorem dualPt_add (h2 : (2 : K) ≠ 0) (h3 : (3 : K) ≠ 0) {b x0 : K} (hb : b ≠ 0)
    (hx0 : x0 ^ 3 = -4 * b) : ∀ P Q, dualPt b x0 (P + Q) = dualPt b x0 P + dualPt b x0 Q := by
  obtain ⟨hx0', hx00, -, hns⟩ := iso_setup h2 h3 hb hx0
  obtain ⟨hFs, hFk⟩ := dualPt_eval h2 h3 hb hx0
  have h108 : (-108 : K) ≠ 0 := by
    have := mul_ne_zero (mul_ne_zero h2 h2) (pow_ne_zero 3 h3)
    intro h; apply this; linear_combination -h
  have hk : ∀ x : K, x ≠ -3 * x0 → x + 3 * x0 ≠ 0 := fun x hx h => hx (by linear_combination h)
  have hk' : ∀ x : K, x ≠ -3 * x0 → -3 * x0 - x ≠ 0 := fun x hx h => hx (by linear_combination -h)
  refine additive_of_lines h2 (dualX x0) (dualY x0) (dualPt b x0) rfl hFk hFs hns
    (fun x y => by unfold dualY; ring) ?_ ?_
  · intro x1 x2 x3 l n hc hk1 hk2 hk3
    have hd : dualDn x0 l n ≠ 0 := by
      rw [dual_den hx0' hc]
      exact mul_ne_zero h108 (mul_ne_zero (mul_ne_zero (hk' _ hk1) (hk' _ hk2)) (hk' _ hk3))
    have e1 := dual_e1 h3 hx0' hc (hk _ hk1) (hk _ hk2) (hk _ hk3) hd
    have e2 := dual_e2 h3 hx0' hc (hk _ hk1) (hk _ hk2) (hk _ hk3) hd
    have l1 := dual_line h3 hx0' hc.onCurve (hk _ hk1) hd
    have l2 := dual_line h3 hx0' hc.swap.onCurve (hk _ hk2) hd
    have l3 := dual_line h3 hx0' hc.rot.rot.onCurve (hk _ hk3) hd
    have c1 := dual_curve h3 hx0' hc.onCurve (hk _ hk1)
    rw [l1] at c1
    refine ⟨_, _, ⟨e1, e2, ?_⟩, l1, l2, l3⟩
    linear_combination (-(dualX x0 x1) ^ 2) * e1 + dualX x0 x1 * e2 - c1
  · intro x2 x3 l n hc hk2
    obtain ⟨a1, a2, a3⟩ := dual_ker h3 hx00 hx0' hc (hk _ hk2)
    exact ⟨fun h => a1 (by linear_combination h), a2, a3⟩

end Maps

end ElligatorPrimeJ0
