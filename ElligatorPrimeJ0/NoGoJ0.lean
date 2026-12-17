/-
Copyright 2026 Saurabh Kumar.
Licensed under the Apache License, Version 2.0 (http://www.apache.org/licenses/LICENSE-2.0).
-/
module

public import ElligatorPrimeJ0.Defs
import Mathlib.Tactic
import Mathlib.Algebra.Polynomial.SpecificDegree

/-!
# The `j = 0` Möbius no-go theorem (Theorem 4)

Let `-b` be a non-cube. For a Möbius map `M = (α, β, γ, δ)` put `N_M = (α X + β)^3 + b (γ X + δ)^3`
and `D_M = γ X + δ`, so that `M(X)^3 + b = N_M / D_M^3` in `K(X)`. Each `N_M` is an irreducible
cubic (it has no roots in `K`), coprime to every `D_{M'}`.

* **Partner lemma.** If `∏_{i ∈ s} (M_i^3 + b) = c R^2` with `c ≠ 0`, every `N_{i₀}` divides some
  other `N_j` (prime divisibility in `K[X]`, using `gcd(num R, denom R) = 1`).
* **Rotation lemma.** If `N_j = λ N_i` then `M_j^3 = M_i^3`: writing `M_j ∘ M_i⁻¹` as
  `(A, B; C, E)`, the binary cubic form identity forces `A B (A E - B C) = 0`; `A = 0` would make
  `-b` a cube, and `B = 0` forces `C = 0`, `A^3 = E^3`.
* Pairs therefore cancel as squares, and induction on `s` reduces to `C c = S^2`, where comparing
  leading coefficients shows that `c` is a square in `K`.
-/

@[expose] public section

namespace ElligatorPrimeJ0

open Polynomial

variable {K : Type*} [Field K]

/-- `3 ≠ 0` in a field of characteristic `≠ 3`. -/
theorem three_ne_zero_of_ringChar (h : ringChar K ≠ 3) : (3 : K) ≠ 0 := by
  intro h3
  have := (ringChar.spec K 3).mp (by exact_mod_cast h3)
  rcases (Nat.dvd_prime Nat.prime_three).mp this with h1 | h1
  · exact one_ne_zero (by exact_mod_cast (ringChar.spec K 1).mpr (by rw [h1]) : (1 : K) = 0)
  · exact h h1

/-- Numerator `(α X + β)^3 + b (γ X + δ)^3`. -/
noncomputable def nPoly (b α β γ δ : K) : K[X] := (C α * X + C β) ^ 3 + C b * (C γ * X + C δ) ^ 3

/-- Denominator `γ X + δ`. -/
noncomputable def dPoly (γ δ : K) : K[X] := C γ * X + C δ

theorem dPoly_ne_zero {α β γ δ : K} (hΔ : α * δ - β * γ ≠ 0) : dPoly γ δ ≠ 0 := by
  intro h
  have h1 := congrArg (coeff · 1) h
  have h0 := congrArg (coeff · 0) h
  simp [dPoly] at h0 h1
  apply hΔ; rw [h0, h1]; ring

theorem dPoly_natDegree_le (γ δ : K) : (dPoly γ δ).natDegree ≤ 1 := by
  unfold dPoly; compute_degree

theorem nPoly_lead {b α β γ δ : K} (hb : ∀ x : K, x ^ 3 + b ≠ 0) (hΔ : α * δ - β * γ ≠ 0) :
    α ^ 3 + b * γ ^ 3 ≠ 0 := by
  by_cases hγ : γ = 0
  · subst hγ
    have hα : α ≠ 0 := by rintro rfl; apply hΔ; ring
    simpa using hα
  · intro h; apply hb (α / γ); field_simp; linear_combination h

theorem nPoly_eq (b α β γ δ : K) : nPoly b α β γ δ = C (α ^ 3 + b * γ ^ 3) * X ^ 3 +
    C (3 * α ^ 2 * β + 3 * b * γ ^ 2 * δ) * X ^ 2 + C (3 * α * β ^ 2 + 3 * b * γ * δ ^ 2) * X +
    C (β ^ 3 + b * δ ^ 3) := by
  simp only [nPoly, map_add, map_mul, map_pow, map_ofNat]; ring

theorem nPoly_natDegree {b α β γ δ : K} (hb : ∀ x : K, x ^ 3 + b ≠ 0)
    (hΔ : α * δ - β * γ ≠ 0) : (nPoly b α β γ δ).natDegree = 3 := by
  rw [nPoly_eq]; exact natDegree_cubic (nPoly_lead hb hΔ)

theorem nPoly_ne_zero {b α β γ δ : K} (hb : ∀ x : K, x ^ 3 + b ≠ 0)
    (hΔ : α * δ - β * γ ≠ 0) : nPoly b α β γ δ ≠ 0 := by
  intro h; have := nPoly_natDegree hb hΔ; rw [h, natDegree_zero] at this; norm_num at this

theorem nPoly_irreducible {b α β γ δ : K} (hb : ∀ x : K, x ^ 3 + b ≠ 0)
    (hΔ : α * δ - β * γ ≠ 0) : Irreducible (nPoly b α β γ δ) := by
  apply irreducible_of_degree_le_three_of_not_isRoot (by rw [nPoly_natDegree hb hΔ]; decide)
  intro x hx
  simp only [IsRoot.def, nPoly, eval_add, eval_mul, eval_pow, eval_C, eval_X] at hx
  by_cases hq : γ * x + δ = 0
  · have hp : α * x + β ≠ 0 := by
      intro hp; apply hΔ
      have e1 : δ = -(γ * x) := by linear_combination hq
      have e2 : β = -(α * x) := by linear_combination hp
      rw [e1, e2]; ring
    rw [hq] at hx; apply hp; simpa using hx
  · apply hb ((α * x + β) / (γ * x + δ))
    rw [div_pow, div_add' _ _ _ (pow_ne_zero 3 hq), div_eq_zero_iff]; left; linear_combination hx

/-- `M(X)^3 + b = N_M / D_M^3` in `K(X)`. -/
theorem ratMob_cube_add (b : K) {α β γ δ : K} (hΔ : α * δ - β * γ ≠ 0) :
    ratMob α β γ δ ^ 3 + RatFunc.C b = algebraMap K[X] (RatFunc K) (nPoly b α β γ δ) /
      algebraMap K[X] (RatFunc K) (dPoly γ δ) ^ 3 := by
  have hD : algebraMap K[X] (RatFunc K) (dPoly γ δ) ≠ 0 := by
    rw [ne_eq, map_eq_zero_iff _ (IsFractionRing.injective K[X] (RatFunc K))]
    exact dPoly_ne_zero hΔ
  have hD' : algebraMap K[X] (RatFunc K) (dPoly γ δ) = RatFunc.C γ * RatFunc.X + RatFunc.C δ := by
    simp [dPoly, RatFunc.algebraMap_C, RatFunc.algebraMap_X]
  have hN : algebraMap K[X] (RatFunc K) (nPoly b α β γ δ) = (RatFunc.C α * RatFunc.X +
      RatFunc.C β) ^ 3 + RatFunc.C b * (RatFunc.C γ * RatFunc.X + RatFunc.C δ) ^ 3 := by
    simp [nPoly, RatFunc.algebraMap_C, RatFunc.algebraMap_X]
  rw [hD'] at hD
  rw [hN, hD', ratMob, div_pow, div_add' _ _ _ (pow_ne_zero 3 hD)]

/-- A binary cubic form in two independent linear polynomials vanishes only if it is zero. -/
theorem form_zero {p q : K[X]} {x k3 k2 k1 k0 : K} (hq0 : q ≠ 0) (hqx : q.eval x = 0)
    (hpx : p.eval x ≠ 0)
    (h : C k3 * p ^ 3 + C k2 * p ^ 2 * q + C k1 * p * q ^ 2 + C k0 * q ^ 3 = 0) :
    k3 = 0 ∧ k2 = 0 ∧ k1 = 0 ∧ k0 = 0 := by
  have hp0 : ∀ n, (p ^ n).eval x ≠ 0 := fun n => by rw [eval_pow]; exact pow_ne_zero n hpx
  have ev' : ∀ {P : K[X]} {k : K} (n : ℕ), C k * p ^ n + q * P = 0 → k = 0 ∧ P = 0 := by
    intro P k n hP
    have e := congrArg (eval x) hP
    simp only [eval_add, eval_mul, eval_C, hqx, zero_mul, add_zero, eval_zero] at e
    have hk : k = 0 := (mul_eq_zero.mp e).resolve_right (hp0 n)
    subst hk
    simp only [map_zero, zero_mul, zero_add] at hP
    exact ⟨rfl, (mul_eq_zero.mp hP).resolve_left hq0⟩
  obtain ⟨h3, h'⟩ := ev' (k := k3) (P := C k2 * p ^ 2 + C k1 * p * q + C k0 * q ^ 2) 3 (by
    linear_combination h)
  obtain ⟨h2, h''⟩ := ev' (k := k2) (P := C k1 * p + C k0 * q) 2 (by linear_combination h')
  obtain ⟨h1, h'''⟩ := ev' (k := k1) (P := C k0) 1 (by linear_combination h'')
  exact ⟨h3, h2, h1, by simpa using h'''⟩

/-- **Rotation lemma.** If `N_{M'} = λ N_M` then `M'^3 = M^3` in `K(X)`. -/
theorem rotation {b α β γ δ α' β' γ' δ' l : K} (h3 : (3 : K) ≠ 0)
    (hb : ∀ x : K, x ^ 3 + b ≠ 0) (hΔ : α * δ - β * γ ≠ 0) (hΔ' : α' * δ' - β' * γ' ≠ 0)
    (h : nPoly b α' β' γ' δ' = C l * nPoly b α β γ δ) :
    ratMob α' β' γ' δ' ^ 3 = ratMob α β γ δ ^ 3 := by
  have hb0 : b ≠ 0 := by simpa using hb 0
  set Δ := α * δ - β * γ
  set A := α' * δ - β' * γ
  set B := β' * α - α' * β
  set Cc := γ' * δ - δ' * γ
  set E := δ' * α - γ' * β
  have hdet : A * E - B * Cc = Δ * (α' * δ' - β' * γ') := by simp only [A, B, Cc, E, Δ]; ring
  have hform : C (A ^ 3 + b * Cc ^ 3 - Δ ^ 3 * l) * dPoly α β ^ 3 +
      C (3 * (A ^ 2 * B + b * Cc ^ 2 * E)) * dPoly α β ^ 2 * dPoly γ δ +
      C (3 * (A * B ^ 2 + b * Cc * E ^ 2)) * dPoly α β * dPoly γ δ ^ 2 +
      C (B ^ 3 + b * E ^ 3 - Δ ^ 3 * l * b) * dPoly γ δ ^ 3 = 0 := by
    have h' := congrArg (C (Δ ^ 3) * ·) h
    simp only [nPoly] at h'
    simp only [dPoly, A, B, Cc, E, Δ, map_add, map_sub, map_mul, map_pow, map_ofNat] at h' ⊢
    linear_combination h'
  have hk : A ^ 3 + b * Cc ^ 3 - Δ ^ 3 * l = 0 ∧ 3 * (A ^ 2 * B + b * Cc ^ 2 * E) = 0 ∧
      3 * (A * B ^ 2 + b * Cc * E ^ 2) = 0 ∧ B ^ 3 + b * E ^ 3 - Δ ^ 3 * l * b = 0 := by
    by_cases hγ : γ = 0
    · have hα : α ≠ 0 := by intro h0; apply hΔ; simp [Δ, h0, hγ]
      have hδ : δ ≠ 0 := by intro h0; apply hΔ; simp [Δ, h0, hγ]
      obtain ⟨e0, e1, e2, e3⟩ := form_zero (p := dPoly γ δ) (q := dPoly α β) (x := -β / α)
        (k3 := B ^ 3 + b * E ^ 3 - Δ ^ 3 * l * b) (k2 := 3 * (A * B ^ 2 + b * Cc * E ^ 2))
        (k1 := 3 * (A ^ 2 * B + b * Cc ^ 2 * E)) (k0 := A ^ 3 + b * Cc ^ 3 - Δ ^ 3 * l)
        (dPoly_ne_zero (α := 0) (β := -1) (by simpa using hα))
        (by simp only [dPoly, eval_add, eval_mul, eval_C, eval_X]; field_simp; ring)
        (by simp [dPoly, hγ, hδ])
        (by linear_combination hform)
      exact ⟨e3, e2, e1, e0⟩
    · refine form_zero (p := dPoly α β) (q := dPoly γ δ) (x := -δ / γ) (dPoly_ne_zero hΔ)
        (by simp only [dPoly, eval_add, eval_mul, eval_C, eval_X]; field_simp; ring) ?_ hform
      simp only [dPoly, eval_add, eval_mul, eval_C, eval_X]
      rw [show α * (-δ / γ) + β = -(α * δ - β * γ) / γ by field_simp; ring]
      exact div_ne_zero (neg_ne_zero.mpr hΔ) hγ
  obtain ⟨k3, k2, k1, k0⟩ := hk
  have k2' : A ^ 2 * B + b * Cc ^ 2 * E = 0 := (mul_eq_zero.mp k2).resolve_left h3
  have k1' : A * B ^ 2 + b * Cc * E ^ 2 = 0 := (mul_eq_zero.mp k1).resolve_left h3
  have hdet0 : A * E - B * Cc ≠ 0 := by rw [hdet]; exact mul_ne_zero hΔ hΔ'
  have hAB : A * B * (A * E - B * Cc) = 0 := by linear_combination E * k2' - Cc * k1'
  rcases mul_eq_zero.mp ((mul_eq_zero.mp hAB).resolve_right hdet0) with hA | hB
  · exfalso
    have hB : B ≠ 0 := by intro hB; apply hdet0; rw [hA, hB]; ring
    have hC : Cc ≠ 0 := by intro hC; apply hdet0; rw [hA, hC]; ring
    have hE : E = 0 := by
      rw [hA] at k2'
      have : (b * Cc ^ 2) * E = 0 := by linear_combination k2'
      exact (mul_eq_zero.mp this).resolve_left (mul_ne_zero hb0 (pow_ne_zero 2 hC))
    apply hb (-b * Cc / B)
    rw [hA] at k3; rw [hE] at k0
    field_simp
    linear_combination b * k0 - b ^ 2 * k3
  · have hA : A ≠ 0 := by intro hA; apply hdet0; rw [hA, hB]; ring
    have hE : E ≠ 0 := by intro hE; apply hdet0; rw [hE, hB]; ring
    have hC : Cc = 0 := by
      rw [hB] at k1'
      have : (b * E ^ 2) * Cc = 0 := by linear_combination k1'
      exact (mul_eq_zero.mp this).resolve_left (mul_ne_zero hb0 (pow_ne_zero 2 hE))
    have hAE : A ^ 3 = E ^ 3 := by
      rw [hC] at k3; rw [hB] at k0
      have : b * (E ^ 3 - A ^ 3) = 0 := by linear_combination k0 - b * k3
      linear_combination -((mul_eq_zero.mp this).resolve_left hb0)
    -- `Δ (α' X + β') = A (α X + β)` and `Δ (γ' X + δ') = E (γ X + δ)`
    have hq : RatFunc.C γ * RatFunc.X + RatFunc.C δ ≠ (0 : RatFunc K) := by
      have := ratMob_cube_add b hΔ
      intro h0
      have hD : algebraMap K[X] (RatFunc K) (dPoly γ δ) = RatFunc.C γ * RatFunc.X + RatFunc.C δ := by
        simp [dPoly, RatFunc.algebraMap_C, RatFunc.algebraMap_X]
      rw [h0, map_eq_zero_iff _ (IsFractionRing.injective K[X] (RatFunc K))] at hD
      exact dPoly_ne_zero hΔ hD
    have hq' : RatFunc.C γ' * RatFunc.X + RatFunc.C δ' ≠ (0 : RatFunc K) := by
      intro h0
      have hD : algebraMap K[X] (RatFunc K) (dPoly γ' δ') = RatFunc.C γ' * RatFunc.X +
          RatFunc.C δ' := by
        simp [dPoly, RatFunc.algebraMap_C, RatFunc.algebraMap_X]
      rw [h0, map_eq_zero_iff _ (IsFractionRing.injective K[X] (RatFunc K))] at hD
      exact dPoly_ne_zero hΔ' hD
    have hΔC : (RatFunc.C Δ : RatFunc K) ≠ 0 := by
      rw [ne_eq, map_eq_zero_iff _ (RatFunc.C (K := K)).injective]; exact hΔ
    have e1 : RatFunc.C Δ * (RatFunc.C α' * RatFunc.X + RatFunc.C β') =
        RatFunc.C A * (RatFunc.C α * RatFunc.X + RatFunc.C β) := by
      have : B = 0 := hB
      simp only [B, A, Δ] at this ⊢
      simp only [map_sub, map_mul]
      have hB' : (RatFunc.C (β' * α - α' * β) : RatFunc K) = 0 := by rw [this, map_zero]
      simp only [map_sub, map_mul] at hB'
      linear_combination (RatFunc.C γ * RatFunc.X + RatFunc.C δ) * hB'
    have e2 : RatFunc.C Δ * (RatFunc.C γ' * RatFunc.X + RatFunc.C δ') =
        RatFunc.C E * (RatFunc.C γ * RatFunc.X + RatFunc.C δ) := by
      have : Cc = 0 := hC
      simp only [Cc, E, Δ] at this ⊢
      simp only [map_sub, map_mul]
      have hC' : (RatFunc.C (γ' * δ - δ' * γ) : RatFunc K) = 0 := by rw [this, map_zero]
      simp only [map_sub, map_mul] at hC'
      linear_combination (RatFunc.C α * RatFunc.X + RatFunc.C β) * hC'
    have hAE' : (RatFunc.C A : RatFunc K) ^ 3 = RatFunc.C E ^ 3 := by
      rw [← map_pow, ← map_pow, hAE]
    unfold ratMob
    rw [div_pow, div_pow, div_eq_div_iff (pow_ne_zero 3 hq') (pow_ne_zero 3 hq)]
    apply mul_left_cancel₀ (pow_ne_zero 3 hΔC)
    set P := RatFunc.C α * RatFunc.X + RatFunc.C β
    set Q := RatFunc.C γ * RatFunc.X + RatFunc.C δ
    set P' := RatFunc.C α' * RatFunc.X + RatFunc.C β'
    set Q' := RatFunc.C γ' * RatFunc.X + RatFunc.C δ'
    set d := (RatFunc.C Δ : RatFunc K)
    linear_combination (((d * P') ^ 2 + d * P' * (RatFunc.C A * P) + (RatFunc.C A * P) ^ 2) *
      Q ^ 3) * e1 - (P ^ 3 * ((d * Q') ^ 2 + d * Q' * (RatFunc.C E * Q) +
      (RatFunc.C E * Q) ^ 2)) * e2 + P ^ 3 * Q ^ 3 * hAE'

/-- If `C c` is a square in `K(X)`, then `c` is a square in `K`. -/
theorem isSquare_of_C_eq_sq {c : K} {S : RatFunc K} (h : RatFunc.C c = S ^ 2) : IsSquare c := by
  by_cases hc : c = 0
  · exact ⟨0, by simp [hc]⟩
  rw [← RatFunc.num_div_denom S, div_pow, eq_div_iff (pow_ne_zero 2 (by
    rw [ne_eq, map_eq_zero_iff _ (IsFractionRing.injective K[X] (RatFunc K))]
    exact RatFunc.denom_ne_zero S)), ← RatFunc.algebraMap_C, ← map_pow, ← map_pow,
    ← map_mul] at h
  have h' := IsFractionRing.injective K[X] (RatFunc K) h
  have hl := congrArg leadingCoeff h'
  rw [leadingCoeff_mul, leadingCoeff_C, leadingCoeff_pow, leadingCoeff_pow] at hl
  have hd : (RatFunc.denom S).leadingCoeff ≠ 0 :=
    leadingCoeff_ne_zero.mpr (RatFunc.denom_ne_zero S)
  refine ⟨(RatFunc.num S).leadingCoeff / (RatFunc.denom S).leadingCoeff, ?_⟩
  field_simp; linear_combination hl

variable {ι : Type*} [DecidableEq ι]

/-- **Partner lemma.** -/
theorem partner {b : K} (hb : ∀ x : K, x ^ 3 + b ≠ 0) (α β γ δ : ι → K)
    (hΔ : ∀ i, α i * δ i - β i * γ i ≠ 0) {s : Finset ι} {i0 : ι} (hi0 : i0 ∈ s) {c : K}
    (hc : c ≠ 0) {R : RatFunc K}
    (h : ∏ i ∈ s, (ratMob (α i) (β i) (γ i) (δ i) ^ 3 + RatFunc.C b) = RatFunc.C c * R ^ 2) :
    ∃ j ∈ s, j ≠ i0 ∧ ∃ l : K, nPoly b (α j) (β j) (γ j) (δ j) =
      C l * nPoly b (α i0) (β i0) (γ i0) (δ i0) := by
  set N := fun i => nPoly b (α i) (β i) (γ i) (δ i)
  set D := fun i => dPoly (γ i) (δ i)
  have hinj : Function.Injective (algebraMap K[X] (RatFunc K)) := IsFractionRing.injective K[X] (RatFunc K)
  have hD : ∀ i, (algebraMap K[X] (RatFunc K)) (D i) ≠ 0 := fun i => by
    rw [ne_eq, map_eq_zero_iff _ hinj]; exact dPoly_ne_zero (hΔ i)
  have hden : (algebraMap K[X] (RatFunc K)) (RatFunc.denom R) ≠ 0 := by
    rw [ne_eq, map_eq_zero_iff _ hinj]; exact RatFunc.denom_ne_zero R
  have hprod : ∏ i ∈ s, (ratMob (α i) (β i) (γ i) (δ i) ^ 3 + RatFunc.C b) =
      (algebraMap K[X] (RatFunc K)) (∏ i ∈ s, N i) / (algebraMap K[X] (RatFunc K)) (∏ i ∈ s, D i) ^ 3 := by
    rw [map_prod, map_prod, ← Finset.prod_pow, ← Finset.prod_div_distrib]
    exact Finset.prod_congr rfl fun i _ => ratMob_cube_add b (hΔ i)
  have hDs : (algebraMap K[X] (RatFunc K)) (∏ i ∈ s, D i) ≠ 0 := by
    rw [map_prod]; exact Finset.prod_ne_zero_iff.mpr fun i _ => hD i
  rw [hprod, ← RatFunc.num_div_denom R, div_pow, div_eq_iff (pow_ne_zero 3 hDs),
    mul_div_assoc', div_mul_eq_mul_div, eq_div_iff (pow_ne_zero 2 hden),
    ← RatFunc.algebraMap_C] at h
  have key : (∏ i ∈ s, N i) * RatFunc.denom R ^ 2 =
      C c * RatFunc.num R ^ 2 * (∏ i ∈ s, D i) ^ 3 := by
    apply hinj; simp only [map_mul, map_pow] at h ⊢; exact h
  -- `key : (∏ N) * den^2 = C c * num^2 * (∏ D)^3`
  have hprime : Prime (N i0) := (nPoly_irreducible hb (hΔ i0)).prime
  have hnot_unit : ¬ IsUnit (N i0) := hprime.not_isUnit
  have hnD : ∀ i, ¬ N i0 ∣ D i := by
    intro i hdvd
    have := natDegree_le_of_dvd hdvd (dPoly_ne_zero (hΔ i))
    rw [nPoly_natDegree hb (hΔ i0)] at this
    have h2 : (D i).natDegree ≤ 1 := dPoly_natDegree_le _ _
    omega
  have hnC : ¬ N i0 ∣ C c := fun hdvd =>
    hnot_unit (isUnit_of_dvd_unit hdvd (isUnit_C.mpr (Ne.isUnit hc)))
  have hsplit : ∏ i ∈ s, N i = N i0 * ∏ i ∈ s.erase i0, N i := (Finset.mul_prod_erase s N hi0).symm
  have hrest : N i0 ∣ ∏ i ∈ s.erase i0, N i := by
    by_cases hnum : N i0 ∣ RatFunc.num R
    · have h2 : N i0 * N i0 ∣ N i0 * ((∏ i ∈ s.erase i0, N i) * RatFunc.denom R ^ 2) := by
        have : N i0 * N i0 ∣ C c * RatFunc.num R ^ 2 * (∏ i ∈ s, D i) ^ 3 :=
          Dvd.dvd.mul_right (Dvd.dvd.mul_left (by rw [sq]; exact mul_dvd_mul hnum hnum) _) _
        rw [← key, hsplit] at this
        simpa only [mul_assoc] using this
      have h3 := (mul_dvd_mul_iff_left hprime.ne_zero).mp h2
      rcases hprime.dvd_or_dvd h3 with h4 | h4
      · exact h4
      · exfalso
        have h5 := hprime.dvd_of_dvd_pow h4
        exact hnot_unit ((RatFunc.isCoprime_num_denom R).isUnit_of_dvd' hnum h5)
    · exfalso
      have : N i0 ∣ C c * RatFunc.num R ^ 2 * (∏ i ∈ s, D i) ^ 3 := by
        rw [← key, hsplit, mul_assoc]; exact dvd_mul_right _ _
      rcases hprime.dvd_or_dvd this with h4 | h4
      · rcases hprime.dvd_or_dvd h4 with h5 | h5
        · exact hnC h5
        · exact hnum (hprime.dvd_of_dvd_pow h5)
      · obtain ⟨i, -, hi⟩ := (hprime.dvd_finsetProd_iff _).mp (hprime.dvd_of_dvd_pow h4)
        exact hnD i hi
  obtain ⟨j, hj, hdvd⟩ := (hprime.dvd_finsetProd_iff _).mp hrest
  refine ⟨j, Finset.mem_of_mem_erase hj, Finset.ne_of_mem_erase hj, ?_⟩
  obtain ⟨k, hk⟩ := hdvd
  have hk0 : k ≠ 0 := by
    rintro rfl; rw [mul_zero] at hk; exact nPoly_ne_zero hb (hΔ j) hk
  have hdeg := congrArg natDegree hk
  rw [natDegree_mul hprime.ne_zero hk0, nPoly_natDegree hb (hΔ j),
    nPoly_natDegree hb (hΔ i0)] at hdeg
  refine ⟨k.coeff 0, ?_⟩
  change N j = C (k.coeff 0) * N i0
  conv_lhs => rw [hk, eq_C_of_natDegree_eq_zero (by omega : k.natDegree = 0)]
  rw [mul_comm]

/-- **Theorem 4**, over an arbitrary finite index set. -/
theorem nogo_finset {b : K} (h3 : (3 : K) ≠ 0) (hb : ∀ x : K, x ^ 3 + b ≠ 0) (α β γ δ : ι → K)
    (hΔ : ∀ i, α i * δ i - β i * γ i ≠ 0) (s : Finset ι) :
    ∀ (c : K) (R : RatFunc K),
      ∏ i ∈ s, (ratMob (α i) (β i) (γ i) (δ i) ^ 3 + RatFunc.C b) = RatFunc.C c * R ^ 2 →
      IsSquare c := by
  induction s using Finset.strongInduction with
  | H s ih =>
  intro c R h
  by_cases hc : c = 0
  · exact ⟨0, by simp [hc]⟩
  set f := fun i => ratMob (α i) (β i) (γ i) (δ i) ^ 3 + RatFunc.C b
  have hf : ∀ i, f i ≠ 0 := by
    intro i
    simp only [f]; rw [ratMob_cube_add b (hΔ i)]
    have hinj := IsFractionRing.injective K[X] (RatFunc K)
    refine div_ne_zero ?_ (pow_ne_zero 3 ?_)
    · rw [ne_eq, map_eq_zero_iff _ hinj]; exact nPoly_ne_zero hb (hΔ i)
    · rw [ne_eq, map_eq_zero_iff _ hinj]; exact dPoly_ne_zero (hΔ i)
  rcases s.eq_empty_or_nonempty with hs | ⟨i0, hi0⟩
  · subst hs
    rw [Finset.prod_empty] at h
    have hR : R ≠ 0 := by rintro rfl; simp at h
    exact isSquare_of_C_eq_sq (S := R⁻¹) (by field_simp; linear_combination -h)
  obtain ⟨j, hj, hji, l, hl⟩ := partner hb α β γ δ hΔ hi0 hc h
  have hfj : f j = f i0 := by
    simp only [f]; rw [rotation h3 hb (hΔ i0) (hΔ j) hl]
  set s' := (s.erase i0).erase j
  have hs' : s' ⊂ s :=
    (Finset.erase_ssubset (Finset.mem_erase.mpr ⟨hji, hj⟩)).trans (Finset.erase_ssubset hi0)
  have hsplit : ∏ i ∈ s, f i = f i0 * f j * ∏ i ∈ s', f i := by
    rw [← Finset.mul_prod_erase s f hi0, ← Finset.mul_prod_erase (s.erase i0) f
      (Finset.mem_erase.mpr ⟨hji, hj⟩), mul_assoc]
  apply ih s' hs' c (R / f i0)
  change ∏ i ∈ s, f i = _ at h
  rw [hsplit, hfj] at h
  rw [div_pow, mul_div_assoc', eq_div_iff (pow_ne_zero 2 (hf i0)), ← h]
  ring

end ElligatorPrimeJ0
