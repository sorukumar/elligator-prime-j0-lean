/-
Copyright 2026 Saurabh Kumar.
Licensed under the Apache License, Version 2.0 (http://www.apache.org/licenses/LICENSE-2.0).
-/
module

public import ElligatorPrimeJ0.Triple
import Mathlib.Tactic

/-!
# Theorem 7: the closed-form CM 3-isogeny `ψ : E_b → E'` and its dual

Kernels, `ψ̂ ∘ ψ = [3]` and `ψ ∘ ψ̂ = [3]`, and the assembled statement.
-/

@[expose] public section

namespace ElligatorPrimeJ0

open WeierstrassCurve.Affine WeierstrassCurve.Affine.Point

variable {K : Type*} [Field K] [DecidableEq K]

theorem isoPt_ker (h2 : (2 : K) ≠ 0) (h3 : (3 : K) ≠ 0) {b x0 : K} (hb : b ≠ 0)
    (hx0 : x0 ^ 3 = -4 * b) (P : (swc 0 b).Point) :
    isoPt b x0 P = 0 ↔ P = 0 ∨ ∃ y h, P = .some x0 y h := by
  obtain ⟨hFs, hFk⟩ := isoPt_eval h2 h3 hb hx0
  rcases P with _ | ⟨x, y, h⟩
  · exact iff_of_true rfl (Or.inl rfl)
  by_cases hx : x = x0
  · subst hx; exact iff_of_true (hFk y h) (Or.inr ⟨y, h, rfl⟩)
  · obtain ⟨h', e⟩ := hFs x y h hx
    rw [e]
    refine iff_of_false (Point.some_ne_zero _) ?_
    rintro (h0 | ⟨y', h'', e'⟩)
    · exact Point.some_ne_zero _ h0
    · exact hx (Point.some.inj e').1

theorem dualPt_ker (h2 : (2 : K) ≠ 0) (h3 : (3 : K) ≠ 0) {b x0 : K} (hb : b ≠ 0)
    (hx0 : x0 ^ 3 = -4 * b) (Q : (swc (-30 * x0 ^ 2) (253 * b)).Point) :
    dualPt b x0 Q = 0 ↔ Q = 0 ∨ ∃ y h, Q = .some (-3 * x0) y h := by
  obtain ⟨hFs, hFk⟩ := dualPt_eval h2 h3 hb hx0
  rcases Q with _ | ⟨x, y, h⟩
  · exact iff_of_true rfl (Or.inl rfl)
  by_cases hx : x = -3 * x0
  · subst hx; exact iff_of_true (hFk y h) (Or.inr ⟨y, h, rfl⟩)
  · obtain ⟨h', e⟩ := hFs x y h hx
    rw [e]
    refine iff_of_false (Point.some_ne_zero _) ?_
    rintro (h0 | ⟨y', h'', e'⟩)
    · exact Point.some_ne_zero _ h0
    · exact hx (Point.some.inj e').1

theorem dual_iso_three (h2 : (2 : K) ≠ 0) (h3 : (3 : K) ≠ 0) {b x0 : K} (hb : b ≠ 0)
    (hx0 : x0 ^ 3 = -4 * b) (P : (swc 0 b).Point) : dualPt b x0 (isoPt b x0 P) = 3 • P := by
  obtain ⟨hx0', hx00, -, -⟩ := iso_setup h2 h3 hb hx0
  obtain ⟨hFs, hFk⟩ := isoPt_eval h2 h3 hb hx0
  obtain ⟨hGs, hGk⟩ := dualPt_eval h2 h3 hb hx0
  rcases P with _ | ⟨x, y, h⟩
  · show (0 : (swc 0 b).Point) = 3 • 0; rw [smul_zero]
  have hc := (swc_nonsingular_iff.mp h).1
  by_cases hx : x = x0
  · subst hx
    rw [hFk]
    have hy : y ≠ 0 := by
      rintro rfl; apply mul_ne_zero h3 hb; linear_combination hc + hx0
    rw [(triple_some h2 h hy).1 (by rw [psi3_E hx0']; ring)]; rfl
  obtain ⟨h', e⟩ := hFs x y h hx
  rw [e]
  have hk : x - x0 ≠ 0 := sub_ne_zero.mpr hx
  have hq0 := isoX_add x0 x hk
  by_cases hX : isoX x0 x = -3 * x0
  · have hxq : x * (x ^ 2 + x0 * x + x0 ^ 2) = 0 := by
      rw [hX, show -3 * x0 + 3 * x0 = (0 : K) by ring, eq_comm, div_eq_zero_iff] at hq0
      exact hq0.resolve_right (pow_ne_zero 2 hk)
    have hy : y ≠ 0 := by
      rintro rfl
      rcases mul_eq_zero.mp hxq with hx' | hq
      · subst hx'; apply hb; linear_combination -hc
      · apply mul_ne_zero h3 hb
        linear_combination (x - x0) * hq + hc + hx0
    have hpt : (Point.some _ _ h' : (swc (-30 * x0 ^ 2) (253 * b)).Point) =
        .some (-3 * x0) (isoY x0 x y) (by rw [hX] at h'; exact h') := pt_congr hX rfl
    have hψ : psi3 0 b x = 0 := by rw [psi3_E hx0']; linear_combination 3 * (x - x0) * hxq
    rw [hpt, hGk, (triple_some h2 h hy).1 hψ]
  have hxq : x ≠ 0 ∧ x ^ 2 + x0 * x + x0 ^ 2 ≠ 0 := by
    have : x * (x ^ 2 + x0 * x + x0 ^ 2) ≠ 0 := by
      intro h0; apply hX
      have : isoX x0 x + 3 * x0 = 0 := by rw [hq0, h0, zero_div]
      linear_combination this
    exact ⟨left_ne_zero_of_mul this, right_ne_zero_of_mul this⟩
  obtain ⟨h'', e'⟩ := hGs _ _ h' hX
  rw [e']
  by_cases hy : y = 0
  · subst hy
    rw [triple_two_torsion]
    refine pt_congr ?_ (by unfold dualY isoY; ring)
    rw [dual_iso_X h3 hx0' hk hxq.1 hxq.2]
    have hg : x ^ 3 + 0 * x + b = 0 := by linear_combination -hc
    unfold t3X; rw [hg]; ring
  · have hψ : psi3 0 b x ≠ 0 := by
      rw [psi3_E hx0']
      exact mul_ne_zero (mul_ne_zero (mul_ne_zero h3 hxq.1) hk) hxq.2
    obtain ⟨h3', e3⟩ := (triple_some h2 h hy).2 hψ
    rw [e3]
    exact pt_congr (dual_iso_X h3 hx0' hk hxq.1 hxq.2) (dual_iso_Y h3 hx0' hk hxq.1 hxq.2)

theorem iso_dual_three (h2 : (2 : K) ≠ 0) (h3 : (3 : K) ≠ 0) {b x0 : K} (hb : b ≠ 0)
    (hx0 : x0 ^ 3 = -4 * b) (Q : (swc (-30 * x0 ^ 2) (253 * b)).Point) :
    isoPt b x0 (dualPt b x0 Q) = 3 • Q := by
  obtain ⟨hx0', hx00, -, -⟩ := iso_setup h2 h3 hb hx0
  obtain ⟨hFs, hFk⟩ := isoPt_eval h2 h3 hb hx0
  obtain ⟨hGs, hGk⟩ := dualPt_eval h2 h3 hb hx0
  rcases Q with _ | ⟨x, y, h⟩
  · show (0 : (swc (-30 * x0 ^ 2) (253 * b)).Point) = 3 • 0; rw [smul_zero]
  have hc := (swc_nonsingular_iff.mp h).1
  by_cases hx : x = -3 * x0
  · subst hx
    rw [hGk]
    have hy : y ≠ 0 := by
      rintro rfl; apply hb; linear_combination -hc - 63 * hx0
    rw [(triple_some h2 h hy).1 (by rw [psi3_E' hx0']; ring)]; rfl
  obtain ⟨h', e⟩ := hGs x y h hx
  rw [e]
  have hk : x + 3 * x0 ≠ 0 := fun h0 => hx (by linear_combination h0)
  have hd0 := dualX_sub h3 x0 x hk
  have h9 : (9 : K) ≠ 0 := by have := mul_ne_zero h3 h3; norm_num at this ⊢; exact this
  by_cases hX : dualX x0 x = x0
  · have hcub : x ^ 3 - 3 * x0 * x ^ 2 - 51 * x0 ^ 2 * x - 100 * x0 ^ 3 = 0 := by
      rw [hX, sub_self, eq_comm, div_eq_zero_iff] at hd0
      exact hd0.resolve_right (mul_ne_zero h9 (pow_ne_zero 2 hk))
    have hy : y ≠ 0 := by
      rintro rfl
      exact bezout_E' h2 h3 hx00 hx0' (by linear_combination -hc) hcub
    have hpt : (Point.some _ _ h' : (swc 0 b).Point) =
        .some x0 (dualY x0 x y) (by rw [hX] at h'; exact h') := pt_congr hX rfl
    rw [hpt, hFk, (triple_some h2 h hy).1 (by rw [psi3_E' hx0', hcub, mul_zero])]
  have hcub : x ^ 3 - 3 * x0 * x ^ 2 - 51 * x0 ^ 2 * x - 100 * x0 ^ 3 ≠ 0 := by
    intro h0; apply hX; rw [← sub_eq_zero, hd0, h0, zero_div]
  obtain ⟨h'', e'⟩ := hFs _ _ h' hX
  rw [e']
  by_cases hy : y = 0
  · subst hy
    rw [triple_two_torsion]
    refine pt_congr ?_ (by unfold dualY isoY; ring)
    rw [iso_dual_X h3 hx0' hk hcub]
    have hg : x ^ 3 + -30 * x0 ^ 2 * x + 253 * b = 0 := by linear_combination -hc
    unfold t3X; rw [hg]; ring
  · have hψ : psi3 (-30 * x0 ^ 2) (253 * b) x ≠ 0 := by
      rw [psi3_E' hx0']; exact mul_ne_zero (mul_ne_zero h3 hk) hcub
    obtain ⟨h3', e3⟩ := (triple_some h2 h hy).2 hψ
    rw [e3]
    exact pt_congr (iso_dual_X h3 hx0' hk hcub) (iso_dual_Y h3 hx0' hk hcub)

/-- **Theorem 7.** -/
theorem iso7_proof (hK : ringChar K ∉ ({2, 3, 5, 11, 23} : Finset ℕ))
    {b x0 : K} (hb : b ≠ 0) (hx0 : x0 ^ 3 = -4 * b) :
    let E := swc (-30 * x0 ^ 2) (253 * b)
    E.Δ = -16 * 243 * b ^ 2 ∧ E.Δ ≠ 0 ∧ E.c₄ ^ 3 = -12288000 * E.Δ ∧ E.c₄ ≠ 0 ∧ E.c₆ ≠ 0 ∧
    (∀ x y : K, y ^ 2 = wg 0 b x → x ≠ x0 →
      isoY x0 x y ^ 2 = wg (-30 * x0 ^ 2) (253 * b) (isoX x0 x)) ∧
    (∀ x y : K, y ^ 2 = wg (-30 * x0 ^ 2) (253 * b) x → x ≠ -3 * x0 →
      dualY x0 x y ^ 2 = wg 0 b (dualX x0 x)) ∧
    (∀ x y h, x ≠ x0 → ∃ h', isoPt b x0 (.some x y h) = .some (isoX x0 x) (isoY x0 x y) h') ∧
    (∀ x y h, x ≠ -3 * x0 →
      ∃ h', dualPt b x0 (.some x y h) = .some (dualX x0 x) (dualY x0 x y) h') ∧
    (∀ P, isoPt b x0 P = 0 ↔ P = 0 ∨ ∃ y h, P = .some x0 y h) ∧
    (∀ Q, dualPt b x0 Q = 0 ↔ Q = 0 ∨ ∃ y h, Q = .some (-3 * x0) y h) ∧
    (∀ P Q, isoPt b x0 (P + Q) = isoPt b x0 P + isoPt b x0 Q) ∧
    (∀ P Q, dualPt b x0 (P + Q) = dualPt b x0 P + dualPt b x0 Q) ∧
    (∀ P, dualPt b x0 (isoPt b x0 P) = 3 • P) ∧ ∀ Q, isoPt b x0 (dualPt b x0 Q) = 3 • Q := by
  intro E
  obtain ⟨h2, h3, -, -, -⟩ := char_facts hK
  obtain ⟨hx0', -, -, -⟩ := iso_setup h2 h3 hb hx0
  obtain ⟨i1, i2, i3, i4, i5⟩ := iso_invariants hK hb hx0
  refine ⟨i1, i2, i3, i4, i5, fun x y h hx => ?_, fun x y h hx => ?_,
    (isoPt_eval h2 h3 hb hx0).1, (dualPt_eval h2 h3 hb hx0).1, isoPt_ker h2 h3 hb hx0,
    dualPt_ker h2 h3 hb hx0, isoPt_add h2 h3 hb hx0, dualPt_add h2 h3 hb hx0,
    dual_iso_three h2 h3 hb hx0, iso_dual_three h2 h3 hb hx0⟩
  · unfold wg at h ⊢; exact psi_curve h3 hx0' h (sub_ne_zero.mpr hx)
  · unfold wg at h ⊢
    exact dual_curve h3 hx0' h (fun h0 => hx (by linear_combination h0))

end ElligatorPrimeJ0
