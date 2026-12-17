/-
Copyright 2026 Saurabh Kumar.
Licensed under the Apache License, Version 2.0 (http://www.apache.org/licenses/LICENSE-2.0).
-/
module

public import ElligatorPrimeJ0.Defs
import Mathlib.Tactic
import ElligatorPrimeJ0.NoGoJ0

/-!
# The sharp `2`-torsion boundary and explicit witnesses (Theorem 5, Theorem 6 (ii))

* A non-affine Möbius map stabilising `x^3 + b` exists iff `-b` is a cube: comparing coefficients
  of `(α X + β)^3 + b (γ X + δ)^3 = λ (X^3 + b)` gives `α β (α δ - β γ) = 0`; `β = 0` forces
  `γ = 0`, while `α = 0` makes `-b γ / β` a cube root of `-b`. Conversely `x ↦ r^2 / x` works.
* The degree-`≤ 2` witness over `𝔽_7` and the six-branch witness over `𝔽_5` are checked by
  normalising in `(ZMod n)[X]` (`ring_nf` followed by `reduce_mod_char`).
-/

@[expose] public section

namespace ElligatorPrimeJ0

open Polynomial

variable {K : Type*} [Field K]

theorem cubic_coeffs {e3 e2 e1 e0 : K} (h : C e3 * X ^ 3 + C e2 * X ^ 2 + C e1 * X + C e0 = 0) :
    e3 = 0 ∧ e2 = 0 ∧ e1 = 0 ∧ e0 = 0 := by
  have c3 := congrArg (coeff · 3) h
  have c2 := congrArg (coeff · 2) h
  have c1 := congrArg (coeff · 1) h
  have c0 := congrArg (coeff · 0) h
  simp only [coeff_add, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C, coeff_zero] at c3 c2 c1 c0
  norm_num at c3 c2 c1 c0
  exact ⟨c3, c2, c1, c0⟩

/-- **Theorem 5 (i).** -/
theorem stab_iff_cube (h3 : (3 : K) ≠ 0) {b : K} (hb : b ≠ 0) :
    (∃ α β γ δ l : K, γ ≠ 0 ∧ α * δ - β * γ ≠ 0 ∧ l ≠ 0 ∧
      (C α * X + C β) ^ 3 + C b * (C γ * X + C δ) ^ 3 = C l * (X ^ 3 + C b)) ↔
      ∃ r : K, r ^ 3 = -b := by
  constructor
  · rintro ⟨α, β, γ, δ, l, hγ, hΔ, -, h⟩
    have h' : C (α ^ 3 + b * γ ^ 3 - l) * X ^ 3 + C (3 * α ^ 2 * β + 3 * b * γ ^ 2 * δ) * X ^ 2 +
        C (3 * α * β ^ 2 + 3 * b * γ * δ ^ 2) * X + C (β ^ 3 + b * δ ^ 3 - l * b) = 0 := by
      have := nPoly_eq b α β γ δ
      simp only [nPoly] at this
      rw [this] at h
      simp only [map_sub, map_mul]
      linear_combination h
    obtain ⟨c3, c2, c1, c0⟩ := cubic_coeffs h'
    have k2 : α ^ 2 * β + b * γ ^ 2 * δ = 0 := by
      have : 3 * (α ^ 2 * β + b * γ ^ 2 * δ) = 0 := by linear_combination c2
      exact (mul_eq_zero.mp this).resolve_left h3
    have k1 : α * β ^ 2 + b * γ * δ ^ 2 = 0 := by
      have : 3 * (α * β ^ 2 + b * γ * δ ^ 2) = 0 := by linear_combination c1
      exact (mul_eq_zero.mp this).resolve_left h3
    have hAB : α * β * (α * δ - β * γ) = 0 := by linear_combination δ * k2 - γ * k1
    rcases mul_eq_zero.mp ((mul_eq_zero.mp hAB).resolve_right hΔ) with hα | hβ
    · have hβ : β ≠ 0 := by intro hβ; apply hΔ; rw [hα, hβ]; ring
      have hδ : δ = 0 := by
        rw [hα] at k2
        have : (b * γ ^ 2) * δ = 0 := by linear_combination k2
        exact (mul_eq_zero.mp this).resolve_left (mul_ne_zero hb (pow_ne_zero 2 hγ))
      refine ⟨-b * γ / β, ?_⟩
      rw [hα] at c3; rw [hδ] at c0
      field_simp
      linear_combination c0 - b * c3
    · exfalso
      have hδ : δ ≠ 0 := by intro hδ; apply hΔ; rw [hδ, hβ]; ring
      rw [hβ] at k2
      have : (b * δ) * γ ^ 2 = 0 := by linear_combination k2
      exact pow_ne_zero 2 hγ ((mul_eq_zero.mp this).resolve_left (mul_ne_zero hb hδ))
  · rintro ⟨r, hr⟩
    have hr0 : r ≠ 0 := by rintro rfl; apply hb; linear_combination hr
    refine ⟨0, r ^ 2, 1, 0, b, one_ne_zero, by simpa using pow_ne_zero 2 hr0, hb, ?_⟩
    simp only [map_zero, map_one, map_pow, zero_mul, zero_add, one_mul, add_zero]
    have : (C r : K[X]) ^ 3 = - C b := by rw [← map_pow, hr, map_neg]
    linear_combination (C r ^ 3 - C b) * this

/-- **Theorem 5 (ii).** The `𝔽_7` witness. -/
theorem witness_F7 : (∀ x : ZMod 7, x ^ 3 + 2 ≠ 0) ∧ ¬ IsSquare (6 : ZMod 7) ∧
    (X * ((3 * X ^ 2 + X + 4) ^ 3 + 2 * X ^ 3)) * ((3 * X ^ 2 + 2 * X + 1) ^ 3 + 2) *
      (X * ((3 * X + 4) ^ 3 + 2 * X ^ 3)) * (X * ((X ^ 2 + 2 * X + 6) ^ 3 + 2 * X ^ 3)) *
      (X * ((3 * X + 3) ^ 3 + 2 * X ^ 3)) * ((3 * X ^ 2 + 5 * X + 1) ^ 3 + 2) *
      ((X ^ 2 + 2) ^ 3 + 2) = (C 6 : (ZMod 7)[X]) * (X ^ 20 + 2 * X ^ 18 + 3 * X ^ 16 +
        3 * X ^ 14 + 4 * X ^ 12 + 5 * X ^ 10 + 2 * X ^ 8 + 5 * X ^ 6 + 6 * X ^ 2) ^ 2 := by
  refine ⟨by decide, by decide, ?_⟩
  rw [show (C 6 : (ZMod 7)[X]) = 6 from rfl]
  ring_nf
  reduce_mod_char

/-- **Theorem 6 (ii).** The six-branch `𝔽_5` witness for `y^2 = x^3 + 2x`. -/
theorem witness_F5 : ¬ IsSquare (-2 : ZMod 5) ∧ IsSquare (-1 : ZMod 5) ∧ ¬ IsSquare (3 : ZMod 5) ∧
    (X * 1 * (X ^ 2 + 2)) * ((X + 1) * (X + 3) * ((X + 3) ^ 2 + 2 * (X + 1) ^ 2)) *
      (X * (2 * X + 4) * ((2 * X + 4) ^ 2 + 2 * X ^ 2)) *
      ((X + 1) * (2 * X + 3) * ((2 * X + 3) ^ 2 + 2 * (X + 1) ^ 2)) *
      (1 * (2 * X + 3) * ((2 * X + 3) ^ 2 + 2)) *
      ((X + 2) * (X + 3) * ((X + 3) ^ 2 + 2 * (X + 2) ^ 2)) = (C 3 : (ZMod 5)[X]) *
      (X ^ 11 + 4 * X ^ 10 + 4 * X ^ 7 + 3 * X ^ 5 + X ^ 2 + 2 * X) ^ 2 := by
  refine ⟨by decide, by decide, by decide, ?_⟩
  rw [show (C 3 : (ZMod 5)[X]) = 3 from rfl]
  ring_nf
  reduce_mod_char

end ElligatorPrimeJ0
