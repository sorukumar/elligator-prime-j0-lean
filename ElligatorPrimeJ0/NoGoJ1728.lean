/-
Copyright 2026 Saurabh Kumar.
Licensed under the Apache License, Version 2.0 (http://www.apache.org/licenses/LICENSE-2.0).
-/
module

public import ElligatorPrimeJ0.Defs
public import ElligatorPrimeJ0.NoGoJ0
import Mathlib.Tactic
import Mathlib.Algebra.Polynomial.SpecificDegree
import ElligatorPrimeJ0.Boundary

/-!
# The `j = 1728`, `m ≤ 4` Möbius no-go theorem (Theorem 6 (i))

Let `char K ≠ 2`, `a ≠ 0`, `-a` a nonsquare, and `-1` a square in `K`.
For a Möbius map `M = (α, β, γ, δ)` with `α δ - β γ ≠ 0`, set
`p = α X + β`, `q = γ X + δ`, and `H = p^2 + a q^2`. Then
`M(X)^3 + a M(X) = (p q H) / (q^2)^2` in `K(X)`, and each `H` is an irreducible quadratic
coprime to every linear factor.

* **Lift to `K[X]`.** Because the denominator is a square, `∏ (M_i^3 + a M_i) = c R^2` lifts
  via `IsCoprime (num S) (denom S)` to `∏ (p_i q_i H_i) = C c * W^2` in `K[X]`.
* **Quadratic pairing.** Irreducibility of `H_i` forces the `H_i` to pair off by proportionality
  `H_j = C l * H_i`. This rules out `m = 1` and `m = 3` immediately.
* **Similitude lemma.** If `H_j = C l * H_i`, writing `(p_j, q_j)` in the basis `(p_i, q_i)`
  yields `Δ p_j = A p_i - μ a C_c q_i`, `Δ q_j = C_c p_i + μ A q_i` with `μ = ±1` and
  `Δ^2 l = A^2 + a C_c^2`.
  - Good pairs (`A = 0` or `C_c = 0`) cancel up to `±1` (a square) times a polynomial square.
  - Bad pairs (`A ≠ 0` and `C_c ≠ 0`) yield four pairwise coprime linear factors whose product is
    square-free, ruling out `m = 2` directly and forcing the two binary quartic forms for `m = 4`
    to be proportional.
* **Binary quartic matching (`m = 4`).** The Klein four-group `{1, τ₁, τ₂, τ₁τ₂}` acts transitively
  on the four factors of `Q_r(U, V) = U V (r U - a V)(U + r V)` multiplying `Q_r` by a square,
  reducing to `P = u U`. The vanishing `U^4` coefficient splits into three algebraic cases, each
  forcing `(r₁^2 + a)(r₂^2 + a) ρ = ±(square)`, hence `IsSquare c`.
-/

@[expose] public section

namespace ElligatorPrimeJ0

open Polynomial

variable {K : Type*} [Field K]

/-- `2 ≠ 0` in a field of characteristic `≠ 2`. -/
theorem two_ne_zero_of_ringChar (h : ringChar K ≠ 2) : (2 : K) ≠ 0 := by
  intro h2
  have := (ringChar.spec K 2).mp (by exact_mod_cast h2)
  rcases (Nat.dvd_prime Nat.prime_two).mp this with h1 | h1
  · exact one_ne_zero (by exact_mod_cast (ringChar.spec K 1).mpr (by rw [h1]) : (1 : K) = 0)
  · exact h h1

/-- If `-1` is a square and `μ^2 = 1`, then `μ` is a square. -/
theorem isSquare_of_sq_eq_one (hneg1 : IsSquare (-1 : K)) {μ : K} (hμ : μ ^ 2 = 1) :
    IsSquare μ := by
  rcases sq_eq_one_iff.mp hμ with rfl | rfl
  · exact IsSquare.one
  · exact hneg1

/-- If `x ≠ 0` is a square and `x * y` is a square, then `y` is a square. -/
theorem isSquare_of_mul_left {x y : K} (hx0 : x ≠ 0) (hx : IsSquare x) (hxy : IsSquare (x * y)) :
    IsSquare y := by
  rcases hx with ⟨u, rfl⟩
  rcases hxy with ⟨v, hv⟩
  have hu : u ≠ 0 := by rintro rfl; simp at hx0
  refine ⟨v / u, ?_⟩
  field_simp
  linear_combination hv

/-- If `C κ * P^2 = C c * W^2` with `κ ≠ 0`, `P ≠ 0`, and `IsSquare κ`, then `IsSquare c`. -/
theorem isSquare_of_C_mul_sq_eq {κ c : K} {P W : K[X]} (hκ0 : κ ≠ 0) (hκ : IsSquare κ)
    (hP : P ≠ 0) (h : C κ * P ^ 2 = C c * W ^ 2) : IsSquare c := by
  by_cases hc : c = 0
  · exact ⟨0, by simp [hc]⟩
  have hLHS : C κ * P ^ 2 ≠ 0 := mul_ne_zero (C_ne_zero.mpr hκ0) (pow_ne_zero 2 hP)
  have hW : W ≠ 0 := by
    intro hW0
    rw [hW0, zero_pow two_ne_zero, mul_zero] at h
    exact hLHS h
  have hl := congrArg leadingCoeff h
  rw [leadingCoeff_mul, leadingCoeff_mul, leadingCoeff_C, leadingCoeff_C,
    leadingCoeff_pow, leadingCoeff_pow] at hl
  have hWl : W.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hW
  rcases hκ with ⟨s, rfl⟩
  refine ⟨s * P.leadingCoeff / W.leadingCoeff, ?_⟩
  field_simp
  linear_combination -hl

/-- If `algebraMap F = C c * S^2` in `K(X)` with `c ≠ 0`, then `F = C c * W^2` in `K[X]`. -/
theorem poly_sq_of_ratFunc_sq {F : K[X]} {c : K} (hc : c ≠ 0) {S : RatFunc K}
    (h : algebraMap K[X] (RatFunc K) F = RatFunc.C c * S ^ 2) :
    ∃ W : K[X], F = C c * W ^ 2 := by
  have hinj := IsFractionRing.injective K[X] (RatFunc K)
  have hden : algebraMap K[X] (RatFunc K) (RatFunc.denom S) ≠ 0 := by
    rw [ne_eq, map_eq_zero_iff _ hinj]
    exact RatFunc.denom_ne_zero S
  rw [← RatFunc.num_div_denom S, div_pow, mul_div_assoc',
    eq_div_iff (pow_ne_zero 2 hden), ← RatFunc.algebraMap_C] at h
  have hpoly : F * RatFunc.denom S ^ 2 = C c * RatFunc.num S ^ 2 := by
    apply hinj
    simp only [map_mul, map_pow] at h ⊢
    exact h
  have hcop : IsCoprime (RatFunc.denom S ^ 2) (RatFunc.num S ^ 2) :=
    (RatFunc.isCoprime_num_denom S).symm.pow
  have hdvd : RatFunc.denom S ^ 2 ∣ C c :=
    hcop.dvd_of_dvd_mul_right ⟨F, by linear_combination -hpoly⟩
  have hdeg : (RatFunc.denom S).natDegree = 0 := by
    have h1 := natDegree_le_of_dvd (dvd_trans (dvd_pow_self _ two_ne_zero) hdvd) (C_ne_zero.mpr hc)
    rw [natDegree_C] at h1
    omega
  set d0 := (RatFunc.denom S).coeff 0
  have hd_eq : RatFunc.denom S = C d0 := eq_C_of_natDegree_eq_zero hdeg
  have hd0 : d0 ≠ 0 := by
    intro h0
    apply RatFunc.denom_ne_zero S
    rw [hd_eq, h0, map_zero]
  refine ⟨C d0⁻¹ * RatFunc.num S, ?_⟩
  rw [hd_eq] at hpoly
  have hinv : C d0⁻¹ * C d0 = (1 : K[X]) := by rw [← map_mul, inv_mul_cancel₀ hd0, map_one]
  linear_combination C d0⁻¹ ^ 2 * hpoly - F * (C d0⁻¹ * C d0 + 1) * hinv

/-- The quadratic factor `(α X + β)^2 + a (γ X + δ)^2` of `M(X)^3 + a M(X)`. -/
noncomputable def hPoly (a α β γ δ : K) : K[X] :=
  dPoly α β ^ 2 + C a * dPoly γ δ ^ 2

theorem pPoly_ne_zero {α β γ δ : K} (hΔ : α * δ - β * γ ≠ 0) : dPoly α β ≠ 0 := by
  intro h
  have h1 := congrArg (coeff · 1) h
  have h0 := congrArg (coeff · 0) h
  simp [dPoly] at h0 h1
  apply hΔ; rw [h0, h1]; ring

theorem hPoly_lead {a α β γ δ : K} (hna : ¬ IsSquare (-a)) (hΔ : α * δ - β * γ ≠ 0) :
    α ^ 2 + a * γ ^ 2 ≠ 0 := by
  by_cases hγ : γ = 0
  · subst hγ
    have hα : α ≠ 0 := by rintro rfl; apply hΔ; ring
    simpa using hα
  · intro h
    apply hna
    refine ⟨α / γ, ?_⟩
    field_simp
    linear_combination -h

theorem hPoly_eq (a α β γ δ : K) : hPoly a α β γ δ =
    C (α ^ 2 + a * γ ^ 2) * X ^ 2 + C (2 * α * β + 2 * a * γ * δ) * X +
      C (β ^ 2 + a * δ ^ 2) := by
  simp only [hPoly, dPoly, map_add, map_mul, map_pow, map_ofNat]
  ring

theorem hPoly_natDegree {a α β γ δ : K} (hna : ¬ IsSquare (-a)) (hΔ : α * δ - β * γ ≠ 0) :
    (hPoly a α β γ δ).natDegree = 2 := by
  rw [hPoly_eq]
  exact natDegree_quadratic (hPoly_lead hna hΔ)

theorem hPoly_ne_zero {a α β γ δ : K} (hna : ¬ IsSquare (-a)) (hΔ : α * δ - β * γ ≠ 0) :
    hPoly a α β γ δ ≠ 0 := by
  intro h
  have := hPoly_natDegree hna hΔ
  rw [h, natDegree_zero] at this
  norm_num at this

theorem hPoly_irreducible {a α β γ δ : K} (hna : ¬ IsSquare (-a)) (hΔ : α * δ - β * γ ≠ 0) :
    Irreducible (hPoly a α β γ δ) := by
  apply irreducible_of_degree_le_three_of_not_isRoot (by rw [hPoly_natDegree hna hΔ]; decide)
  intro x hx
  simp only [IsRoot.def, hPoly, dPoly, eval_add, eval_mul, eval_pow, eval_C, eval_X] at hx
  by_cases hq : γ * x + δ = 0
  · have hp : α * x + β ≠ 0 := by
      intro hp; apply hΔ
      have e1 : δ = -(γ * x) := by linear_combination hq
      have e2 : β = -(α * x) := by linear_combination hp
      rw [e1, e2]; ring
    rw [hq] at hx; apply hp; simpa using hx
  · apply hna
    refine ⟨(α * x + β) / (γ * x + δ), ?_⟩
    rw [← sq, div_pow, eq_div_iff (pow_ne_zero 2 hq)]
    linear_combination -hx

theorem hPoly_not_dvd_deg_le_one {a α β γ δ : K} (hna : ¬ IsSquare (-a))
    (hΔ : α * δ - β * γ ≠ 0) {L : K[X]} (hL0 : L ≠ 0) (hLdeg : L.natDegree ≤ 1) :
    ¬ hPoly a α β γ δ ∣ L := by
  intro hdvd
  have h1 := natDegree_le_of_dvd hdvd hL0
  rw [hPoly_natDegree hna hΔ] at h1
  omega

/-- `M(X)^3 + a M(X) = (p q H) / (q^2)^2` in `K(X)`. -/
theorem ratMob_cube_add_mul (a : K) {α β γ δ : K} (hΔ : α * δ - β * γ ≠ 0) :
    ratMob α β γ δ ^ 3 + RatFunc.C a * ratMob α β γ δ =
      algebraMap K[X] (RatFunc K) (dPoly α β * dPoly γ δ * hPoly a α β γ δ) /
        algebraMap K[X] (RatFunc K) (dPoly γ δ ^ 2) ^ 2 := by
  have hinj := IsFractionRing.injective K[X] (RatFunc K)
  have hD : algebraMap K[X] (RatFunc K) (dPoly γ δ) ≠ 0 := by
    rw [ne_eq, map_eq_zero_iff _ hinj]
    exact dPoly_ne_zero hΔ
  have hD' : algebraMap K[X] (RatFunc K) (dPoly γ δ) = RatFunc.C γ * RatFunc.X + RatFunc.C δ := by
    simp [dPoly, RatFunc.algebraMap_C, RatFunc.algebraMap_X]
  have hP' : algebraMap K[X] (RatFunc K) (dPoly α β) = RatFunc.C α * RatFunc.X + RatFunc.C β := by
    simp [dPoly, RatFunc.algebraMap_C, RatFunc.algebraMap_X]
  have hH' : algebraMap K[X] (RatFunc K) (hPoly a α β γ δ) =
      (RatFunc.C α * RatFunc.X + RatFunc.C β) ^ 2 +
        RatFunc.C a * (RatFunc.C γ * RatFunc.X + RatFunc.C δ) ^ 2 := by
    simp [hPoly, dPoly, RatFunc.algebraMap_C, RatFunc.algebraMap_X]
  rw [hD'] at hD
  simp only [map_mul, map_pow, hP', hD', hH', ratMob]
  field_simp [hD]

/-- A binary quadratic form in two independent linear polynomials vanishes only if it is zero. -/
theorem form_zero2 {p q : K[X]} {x k2 k1 k0 : K} (hq0 : q ≠ 0) (hqx : q.eval x = 0)
    (hpx : p.eval x ≠ 0) (h : C k2 * p ^ 2 + C k1 * p * q + C k0 * q ^ 2 = 0) :
    k2 = 0 ∧ k1 = 0 ∧ k0 = 0 := by
  have hp0 : ∀ n, (p ^ n).eval x ≠ 0 := fun n => by rw [eval_pow]; exact pow_ne_zero n hpx
  have ev' : ∀ {P : K[X]} {k : K} (n : ℕ), C k * p ^ n + q * P = 0 → k = 0 ∧ P = 0 := by
    intro P k n hP
    have e := congrArg (eval x) hP
    simp only [eval_add, eval_mul, eval_C, hqx, zero_mul, add_zero, eval_zero] at e
    have hk : k = 0 := (mul_eq_zero.mp e).resolve_right (hp0 n)
    subst hk
    simp only [map_zero, zero_mul, zero_add] at hP
    exact ⟨rfl, (mul_eq_zero.mp hP).resolve_left hq0⟩
  obtain ⟨h2, h'⟩ := ev' (k := k2) (P := C k1 * p + C k0 * q) 2 (by linear_combination h)
  obtain ⟨h1, h''⟩ := ev' (k := k1) (P := C k0) 1 (by linear_combination h')
  exact ⟨h2, h1, by simpa using h''⟩

/-- A binary quartic form in two independent linear polynomials vanishes only if it is zero. -/
theorem form_zero4 {p q : K[X]} {x k4 k3 k2 k1 k0 : K} (hq0 : q ≠ 0) (hqx : q.eval x = 0)
    (hpx : p.eval x ≠ 0)
    (h : C k4 * p ^ 4 + C k3 * p ^ 3 * q + C k2 * p ^ 2 * q ^ 2 +
      C k1 * p * q ^ 3 + C k0 * q ^ 4 = 0) :
    k4 = 0 ∧ k3 = 0 ∧ k2 = 0 ∧ k1 = 0 ∧ k0 = 0 := by
  have hp0 : ∀ n, (p ^ n).eval x ≠ 0 := fun n => by rw [eval_pow]; exact pow_ne_zero n hpx
  have ev' : ∀ {P : K[X]} {k : K} (n : ℕ), C k * p ^ n + q * P = 0 → k = 0 ∧ P = 0 := by
    intro P k n hP
    have e := congrArg (eval x) hP
    simp only [eval_add, eval_mul, eval_C, hqx, zero_mul, add_zero, eval_zero] at e
    have hk : k = 0 := (mul_eq_zero.mp e).resolve_right (hp0 n)
    subst hk
    simp only [map_zero, zero_mul, zero_add] at hP
    exact ⟨rfl, (mul_eq_zero.mp hP).resolve_left hq0⟩
  obtain ⟨h4, h'⟩ := ev' (k := k4)
    (P := C k3 * p ^ 3 + C k2 * p ^ 2 * q + C k1 * p * q ^ 2 + C k0 * q ^ 3) 4
    (by linear_combination h)
  obtain ⟨h3, h''⟩ := ev' (k := k3)
    (P := C k2 * p ^ 2 + C k1 * p * q + C k0 * q ^ 2) 3 (by linear_combination h')
  obtain ⟨h2, h'''⟩ := ev' (k := k2) (P := C k1 * p + C k0 * q) 2 (by linear_combination h'')
  obtain ⟨h1, h''''⟩ := ev' (k := k1) (P := C k0) 1 (by linear_combination h''')
  exact ⟨h4, h3, h2, h1, by simpa using h''''⟩

theorem bin_quad_zero {α β γ δ k2 k1 k0 : K} (hΔ : α * δ - β * γ ≠ 0)
    (h : C k2 * dPoly α β ^ 2 + C k1 * dPoly α β * dPoly γ δ + C k0 * dPoly γ δ ^ 2 = 0) :
    k2 = 0 ∧ k1 = 0 ∧ k0 = 0 := by
  by_cases hγ : γ = 0
  · have hα : α ≠ 0 := by intro h0; apply hΔ; simp [h0, hγ]
    have hδ : δ ≠ 0 := by intro h0; apply hΔ; simp [h0, hγ]
    obtain ⟨e0, e1, e2⟩ := form_zero2 (p := dPoly γ δ) (q := dPoly α β) (x := -β / α)
      (k2 := k0) (k1 := k1) (k0 := k2) (pPoly_ne_zero hΔ)
      (by simp only [dPoly, eval_add, eval_mul, eval_C, eval_X]; field_simp; ring)
      (by simp [dPoly, hγ, hδ]) (by linear_combination h)
    exact ⟨e2, e1, e0⟩
  · refine form_zero2 (p := dPoly α β) (q := dPoly γ δ) (x := -δ / γ) (dPoly_ne_zero hΔ)
      (by simp only [dPoly, eval_add, eval_mul, eval_C, eval_X]; field_simp; ring) ?_ h
    simp only [dPoly, eval_add, eval_mul, eval_C, eval_X]
    rw [show α * (-δ / γ) + β = -(α * δ - β * γ) / γ by field_simp; ring]
    exact div_ne_zero (neg_ne_zero.mpr hΔ) hγ

theorem bin_quartic_zero {α β γ δ k4 k3 k2 k1 k0 : K} (hΔ : α * δ - β * γ ≠ 0)
    (h : C k4 * dPoly α β ^ 4 + C k3 * dPoly α β ^ 3 * dPoly γ δ +
      C k2 * dPoly α β ^ 2 * dPoly γ δ ^ 2 + C k1 * dPoly α β * dPoly γ δ ^ 3 +
      C k0 * dPoly γ δ ^ 4 = 0) :
    k4 = 0 ∧ k3 = 0 ∧ k2 = 0 ∧ k1 = 0 ∧ k0 = 0 := by
  by_cases hγ : γ = 0
  · have hα : α ≠ 0 := by intro h0; apply hΔ; simp [h0, hγ]
    have hδ : δ ≠ 0 := by intro h0; apply hΔ; simp [h0, hγ]
    obtain ⟨e0, e1, e2, e3, e4⟩ := form_zero4 (p := dPoly γ δ) (q := dPoly α β) (x := -β / α)
      (k4 := k0) (k3 := k1) (k2 := k2) (k1 := k3) (k0 := k4) (pPoly_ne_zero hΔ)
      (by simp only [dPoly, eval_add, eval_mul, eval_C, eval_X]; field_simp; ring)
      (by simp [dPoly, hγ, hδ]) (by linear_combination h)
    exact ⟨e4, e3, e2, e1, e0⟩
  · refine form_zero4 (p := dPoly α β) (q := dPoly γ δ) (x := -δ / γ) (dPoly_ne_zero hΔ)
      (by simp only [dPoly, eval_add, eval_mul, eval_C, eval_X]; field_simp; ring) ?_ h
    simp only [dPoly, eval_add, eval_mul, eval_C, eval_X]
    rw [show α * (-δ / γ) + β = -(α * δ - β * γ) / γ by field_simp; ring]
    exact div_ne_zero (neg_ne_zero.mpr hΔ) hγ

/-- **Similitude lemma.** If `H_{M'} = l * H_M`, then `M' ∘ M⁻¹` is a similitude of `U^2 + a V^2`:
`Δ p' = A p - μ a C_c q` and `Δ q' = C_c p + μ A q` with `μ^2 = 1` and `Δ^2 l = A^2 + a C_c^2`. -/
theorem similitude {a α β γ δ α' β' γ' δ' l : K} (h2 : (2 : K) ≠ 0) (ha : a ≠ 0)
    (hΔ : α * δ - β * γ ≠ 0) (hΔ' : α' * δ' - β' * γ' ≠ 0)
    (h : hPoly a α' β' γ' δ' = C l * hPoly a α β γ δ) :
    ∃ A Cc μ : K, μ ^ 2 = 1 ∧ (α * δ - β * γ) ^ 2 * l = A ^ 2 + a * Cc ^ 2 ∧
      A ^ 2 + a * Cc ^ 2 ≠ 0 ∧
      C (α * δ - β * γ) * dPoly α' β' = C A * dPoly α β - C (μ * a * Cc) * dPoly γ δ ∧
      C (α * δ - β * γ) * dPoly γ' δ' = C Cc * dPoly α β + C (μ * A) * dPoly γ δ := by
  set Δ := α * δ - β * γ
  set A := α' * δ - β' * γ
  set B := β' * α - α' * β
  set Cc := γ' * δ - δ' * γ
  set E := δ' * α - γ' * β
  have hp' : C Δ * dPoly α' β' = C A * dPoly α β + C B * dPoly γ δ := by
    simp only [dPoly, A, B, Δ, map_sub, map_mul]; ring
  have hq' : C Δ * dPoly γ' δ' = C Cc * dPoly α β + C E * dPoly γ δ := by
    simp only [dPoly, Cc, E, Δ, map_sub, map_mul]; ring
  have hdet : A * E - B * Cc = Δ * (α' * δ' - β' * γ') := by simp only [A, B, Cc, E, Δ]; ring
  have hdet0 : A * E - B * Cc ≠ 0 := by rw [hdet]; exact mul_ne_zero hΔ hΔ'
  have hform : C (A ^ 2 + a * Cc ^ 2 - Δ ^ 2 * l) * dPoly α β ^ 2 +
      C (2 * (A * B + a * Cc * E)) * dPoly α β * dPoly γ δ +
      C (B ^ 2 + a * E ^ 2 - Δ ^ 2 * l * a) * dPoly γ δ ^ 2 = 0 := by
    have h' := congrArg (C (Δ ^ 2) * ·) h
    simp only [hPoly] at h'
    simp only [map_add, map_sub, map_mul, map_pow, map_ofNat] at h' ⊢
    linear_combination h' - (C Δ * dPoly α' β' + (C A * dPoly α β + C B * dPoly γ δ)) * hp' -
      C a * (C Δ * dPoly γ' δ' + (C Cc * dPoly α β + C E * dPoly γ δ)) * hq'
  obtain ⟨k2, k1, k0⟩ := bin_quad_zero hΔ hform
  have hAB : A * B + a * Cc * E = 0 := (mul_eq_zero.mp k1).resolve_left h2
  have hBE : B ^ 2 + a * E ^ 2 = a * (A ^ 2 + a * Cc ^ 2) := by
    linear_combination k0 - a * k2
  have hbrahma : a * ((A * E - B * Cc) ^ 2 - (A ^ 2 + a * Cc ^ 2) ^ 2) = 0 := by
    linear_combination (A ^ 2 + a * Cc ^ 2) * hBE - (A * B + a * Cc * E) * hAB
  have hsq : (A * E - B * Cc) ^ 2 = (A ^ 2 + a * Cc ^ 2) ^ 2 := by
    linear_combination (mul_eq_zero.mp hbrahma).resolve_left ha
  have hN0 : A ^ 2 + a * Cc ^ 2 ≠ 0 := by
    intro h0
    rw [h0, zero_pow two_ne_zero] at hsq
    exact hdet0 (sq_eq_zero_iff.mp hsq)
  have hmu_cases : A * E - B * Cc = A ^ 2 + a * Cc ^ 2 ∨
      A * E - B * Cc = -(A ^ 2 + a * Cc ^ 2) := sq_eq_sq_iff_eq_or_eq_neg.mp hsq
  have finish : ∀ μ : K, μ ^ 2 = 1 → A * E - B * Cc = μ * (A ^ 2 + a * Cc ^ 2) →
      ∃ A Cc μ : K, μ ^ 2 = 1 ∧ Δ ^ 2 * l = A ^ 2 + a * Cc ^ 2 ∧ A ^ 2 + a * Cc ^ 2 ≠ 0 ∧
        C Δ * dPoly α' β' = C A * dPoly α β - C (μ * a * Cc) * dPoly γ δ ∧
        C Δ * dPoly γ' δ' = C Cc * dPoly α β + C (μ * A) * dPoly γ δ := by
    intro μ hμ hrel
    have hB : B = -(μ * a * Cc) := by
      have : (A ^ 2 + a * Cc ^ 2) * (B + μ * a * Cc) = 0 := by
        linear_combination A * hAB - a * Cc * hrel
      linear_combination (mul_eq_zero.mp this).resolve_left hN0
    have hE : E = μ * A := by
      have : (A ^ 2 + a * Cc ^ 2) * (E - μ * A) = 0 := by
        linear_combination Cc * hAB + A * hrel
      linear_combination (mul_eq_zero.mp this).resolve_left hN0
    refine ⟨A, Cc, μ, hμ, by linear_combination -k2, hN0, ?_, ?_⟩
    · rw [hp', hB, map_neg]; ring
    · rw [hq', hE]
  rcases hmu_cases with hpos | hneg
  · exact finish 1 (by ring) (by linear_combination hpos)
  · exact finish (-1) (by ring) (by linear_combination hneg)

/-- Pairing step in `K[X]`: every `H_{i₀}` in `s` must be proportional to another `H_j` in `s`,
and removing the pair cancels `H_{i₀}^2` from the square `W^2`. -/
theorem hPoly_partner_step {ι : Type*} [DecidableEq ι] {a : K} (hna : ¬ IsSquare (-a))
    (α β γ δ : ι → K) (hΔ : ∀ i, α i * δ i - β i * γ i ≠ 0) {s : Finset ι} {i0 : ι}
    (hi0 : i0 ∈ s) {L : K[X]} (hL : ∀ i, ¬ hPoly a (α i) (β i) (γ i) (δ i) ∣ L)
    {κ c : K} (hκ : κ ≠ 0) (hc : c ≠ 0) {W : K[X]}
    (h : C κ * (∏ i ∈ s, hPoly a (α i) (β i) (γ i) (δ i)) * L = C c * W ^ 2) :
    ∃ j ∈ s, j ≠ i0 ∧ ∃ l : K, l ≠ 0 ∧
      hPoly a (α j) (β j) (γ j) (δ j) = C l * hPoly a (α i0) (β i0) (γ i0) (δ i0) ∧
      ∃ W' : K[X],
        C (κ * l) * (∏ i ∈ (s.erase i0).erase j, hPoly a (α i) (β i) (γ i) (δ i)) * L =
          C c * W' ^ 2 := by
  set H := fun i => hPoly a (α i) (β i) (γ i) (δ i)
  have hprime : Prime (H i0) := (hPoly_irreducible hna (hΔ i0)).prime
  have hnC : ∀ u : K, u ≠ 0 → ¬ H i0 ∣ C u := fun u hu hdvd =>
    hprime.not_isUnit (isUnit_of_dvd_unit hdvd (isUnit_C.mpr (Ne.isUnit hu)))
  have hsplit1 : ∏ i ∈ s, H i = H i0 * ∏ i ∈ s.erase i0, H i :=
    (Finset.mul_prod_erase s H hi0).symm
  have hW_dvd : H i0 ∣ W := by
    have h1 : H i0 ∣ C c * W ^ 2 := by
      rw [← h, hsplit1]
      exact ⟨C κ * (∏ i ∈ s.erase i0, H i) * L, by ring⟩
    rcases hprime.dvd_or_dvd h1 with h2 | h2
    · exact absurd h2 (hnC c hc)
    · exact hprime.dvd_of_dvd_pow h2
  obtain ⟨W', hW'⟩ := hW_dvd
  have hcancel1 : C κ * (∏ i ∈ s.erase i0, H i) * L = C c * H i0 * W' ^ 2 := by
    apply mul_left_cancel₀ hprime.ne_zero
    calc H i0 * (C κ * (∏ i ∈ s.erase i0, H i) * L)
        = C κ * (∏ i ∈ s, H i) * L := by rw [hsplit1]; ring
      _ = C c * W ^ 2 := h
      _ = H i0 * (C c * H i0 * W' ^ 2) := by rw [hW']; ring
  have hdvd_rest : H i0 ∣ ∏ i ∈ s.erase i0, H i := by
    have h1 : H i0 ∣ C κ * (∏ i ∈ s.erase i0, H i) * L :=
      ⟨C c * W' ^ 2, by rw [hcancel1]; ring⟩
    rcases hprime.dvd_or_dvd h1 with h2 | h2
    · rcases hprime.dvd_or_dvd h2 with h3 | h3
      · exact absurd h3 (hnC κ hκ)
      · exact h3
    · exact absurd h2 (hL i0)
  obtain ⟨j, hj_er, hdvd_j⟩ := (hprime.dvd_finsetProd_iff _).mp hdvd_rest
  obtain ⟨k, hk⟩ := hdvd_j
  have hk0 : k ≠ 0 := by
    rintro rfl; rw [mul_zero] at hk; exact hPoly_ne_zero hna (hΔ j) hk
  have hdeg := congrArg natDegree hk
  rw [natDegree_mul hprime.ne_zero hk0, hPoly_natDegree hna (hΔ j),
    hPoly_natDegree hna (hΔ i0)] at hdeg
  set l := k.coeff 0
  have hk_eq : k = C l := eq_C_of_natDegree_eq_zero (by omega)
  have hl0 : l ≠ 0 := by
    intro h0; apply hk0; rw [hk_eq, h0, map_zero]
  have hHj : H j = C l * H i0 := by rw [hk, hk_eq, mul_comm]
  have hsplit2 : ∏ i ∈ s.erase i0, H i = H j * ∏ i ∈ (s.erase i0).erase j, H i :=
    (Finset.mul_prod_erase (s.erase i0) H hj_er).symm
  refine ⟨j, Finset.mem_of_mem_erase hj_er, Finset.ne_of_mem_erase hj_er, l, hl0, hHj, W', ?_⟩
  apply mul_left_cancel₀ hprime.ne_zero
  calc H i0 * (C (κ * l) * (∏ i ∈ (s.erase i0).erase j, H i) * L)
      = C κ * (H j * ∏ i ∈ (s.erase i0).erase j, H i) * L := by rw [hHj, map_mul]; ring
    _ = C κ * (∏ i ∈ s.erase i0, H i) * L := by rw [← hsplit2]
    _ = C c * H i0 * W' ^ 2 := hcancel1
    _ = H i0 * (C c * W' ^ 2) := by ring

/-- Two linearly independent linear combinations of `dPoly α β` and `dPoly γ δ` are coprime. -/
theorem isCoprime_linComb {α β γ δ u1 v1 u2 v2 : K} (hΔ : α * δ - β * γ ≠ 0)
    (hd : u1 * v2 - v1 * u2 ≠ 0) :
    IsCoprime (C u1 * dPoly α β + C v1 * dPoly γ δ) (C u2 * dPoly α β + C v2 * dPoly γ δ) := by
  set D := (α * δ - β * γ) * (u1 * v2 - v1 * u2)
  have hD : D ≠ 0 := mul_ne_zero hΔ hd
  refine ⟨C ((-γ * v2 - α * u2) / D), C ((γ * v1 + α * u1) / D), ?_⟩
  have hinv : C D⁻¹ * C D = (1 : K[X]) := by rw [← map_mul, inv_mul_cancel₀ hD, map_one]
  simp only [div_eq_mul_inv, dPoly, D, map_mul, map_add, map_sub, map_neg] at hinv ⊢
  linear_combination hinv

theorem linComb_ne_zero {α β γ δ u v : K} (hΔ : α * δ - β * γ ≠ 0) (huv : u ≠ 0 ∨ v ≠ 0) :
    C u * dPoly α β + C v * dPoly γ δ ≠ 0 := by
  intro h
  have h1 := congrArg (coeff · 1) h
  have h0 := congrArg (coeff · 0) h
  simp [dPoly] at h0 h1
  have hu : (α * δ - β * γ) * u = 0 := by linear_combination δ * h1 - γ * h0
  have hv : (α * δ - β * γ) * v = 0 := by linear_combination -β * h1 + α * h0
  rcases huv with hu0 | hv0
  · exact hu0 ((mul_eq_zero.mp hu).resolve_left hΔ)
  · exact hv0 ((mul_eq_zero.mp hv).resolve_left hΔ)

theorem linComb_natDegree_le {α β γ δ u v : K} :
    (C u * dPoly α β + C v * dPoly γ δ).natDegree ≤ 1 := by
  unfold dPoly
  compute_degree

/-- If a square-free product of four pairwise coprime degree-`≤ 1` polynomials `L1 L2 L3 L4`
satisfies `C Λ * (L1 L2 L3 L4) * F2 = C c * W^2` (`Λ, c ≠ 0`), then `L1 L2 L3 L4 ∣ F2`. -/
theorem sqfree_quad_dvd {L1 L2 L3 L4 F2 W : K[X]} {Λ c : K} (hΛ : Λ ≠ 0) (hc : c ≠ 0)
    (h10 : L1 ≠ 0) (h20 : L2 ≠ 0) (h30 : L3 ≠ 0) (h40 : L4 ≠ 0)
    (hd1 : L1.natDegree ≤ 1) (hd2 : L2.natDegree ≤ 1)
    (hd3 : L3.natDegree ≤ 1) (hd4 : L4.natDegree ≤ 1)
    (h12 : IsCoprime L1 L2) (h13 : IsCoprime L1 L3) (h14 : IsCoprime L1 L4)
    (h23 : IsCoprime L2 L3) (h24 : IsCoprime L2 L4) (h34 : IsCoprime L3 L4)
    (heq : C Λ * (L1 * L2 * L3 * L4) * F2 = C c * W ^ 2) :
    L1 * L2 * L3 * L4 ∣ F2 := by
  have single : ∀ {P R : K[X]}, P ≠ 0 → P.natDegree ≤ 1 → IsCoprime P R →
      C Λ * (P * R) * F2 = C c * W ^ 2 → P ∣ F2 := by
    intro P R hP0 hPdeg hPR hPR_eq
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hPdeg with h0 | h1
    · have hu : IsUnit P := by
        rw [eq_C_of_natDegree_eq_zero h0]
        exact isUnit_C.mpr (Ne.isUnit (by intro h'; apply hP0; rw [eq_C_of_natDegree_eq_zero h0, h', map_zero]))
      exact hu.dvd
    · have hprime : Prime P := (irreducible_of_degree_eq_one (by
        rw [degree_eq_natDegree hP0, h1]; rfl)).prime
      have hP_W : P ∣ W := by
        have h1' : P ∣ C c * W ^ 2 := ⟨C Λ * R * F2, by rw [← hPR_eq]; ring⟩
        rcases hprime.dvd_or_dvd h1' with h2' | h2'
        · exact absurd h2' fun hdvd =>
            hprime.not_isUnit (isUnit_of_dvd_unit hdvd (isUnit_C.mpr (Ne.isUnit hc)))
        · exact hprime.dvd_of_dvd_pow h2'
      obtain ⟨W', rfl⟩ := hP_W
      have hdvd_rem : P ∣ (C Λ * R) * F2 := by
        refine ⟨C c * W' ^ 2, ?_⟩
        apply mul_left_cancel₀ hP0
        calc P * ((C Λ * R) * F2) = C Λ * (P * R) * F2 := by ring
          _ = C c * (P * W') ^ 2 := hPR_eq
          _ = P * (P * (C c * W' ^ 2)) := by ring
      have hcop_LR : IsCoprime P (C Λ * R) :=
        IsCoprime.mul_right ⟨0, C Λ⁻¹, by simp [← map_mul, inv_mul_cancel₀ hΛ]⟩ hPR
      exact hcop_LR.dvd_of_dvd_mul_left hdvd_rem
  have d1 : L1 ∣ F2 := single h10 hd1 (h12.mul_right (h13.mul_right h14))
    (by linear_combination heq)
  have d2 : L2 ∣ F2 := single h20 hd2 (h12.symm.mul_right (h23.mul_right h24))
    (by linear_combination heq)
  have d3 : L3 ∣ F2 := single h30 hd3 (h13.symm.mul_right (h23.symm.mul_right h34))
    (by linear_combination heq)
  have d4 : L4 ∣ F2 := single h40 hd4 (h14.symm.mul_right (h24.symm.mul_right h34.symm))
    (by linear_combination heq)
  have d12 : L1 * L2 ∣ F2 := h12.mul_dvd d1 d2
  have d123 : L1 * L2 * L3 ∣ F2 := (h13.mul_left h23).mul_dvd d12 d3
  exact ((h14.mul_left h24).mul_left h34).mul_dvd d123 d4

/-- The binary quartic `Q_r(P, Q) = P Q (r P - a Q)(P + r Q)`. -/
def qForm {R : Type*} [CommRing R] (a r P Q : R) : R :=
  P * Q * (r * P - a * Q) * (P + r * Q)

/-- Identity of binary quartics `Q_{r2}(u U + v V, w U + z V) = ρ Q_{r1}(U, V)` for all `U, V`. -/
def QuarticEq (a r1 r2 u v w z ρ : K) : Prop :=
  ∀ U V : K[X],
    qForm (C a) (C r2) (C u * U + C v * V) (C w * U + C z * V) = C ρ * qForm (C a) (C r1) U V

/-- Lift a quartic polynomial identity in `(dPoly α β, dPoly γ δ)` to a universal binary quartic
identity `QuarticEq`. -/
theorem quarticEq_of_poly {a r1 r2 u v w z ρ α β γ δ : K} (hΔ : α * δ - β * γ ≠ 0)
    (h : qForm (C a) (C r2) (C u * dPoly α β + C v * dPoly γ δ)
        (C w * dPoly α β + C z * dPoly γ δ) =
      C ρ * qForm (C a) (C r1) (dPoly α β) (dPoly γ δ)) :
    QuarticEq a r1 r2 u v w z ρ := by
  set u1 := u; set v1 := v
  set u2 := w; set v2 := z
  set u3 := r2 * u - a * w; set v3 := r2 * v - a * z
  set u4 := u + r2 * w; set v4 := v + r2 * z
  set k4 := u1 * u2 * u3 * u4
  set k3 := u1 * u2 * u3 * v4 + u1 * u2 * v3 * u4 + u1 * v2 * u3 * u4 + v1 * u2 * u3 * u4 - ρ * r1
  set k2 := u1 * u2 * v3 * v4 + u1 * v2 * u3 * v4 + u1 * v2 * v3 * u4 +
    v1 * u2 * u3 * v4 + v1 * u2 * v3 * u4 + v1 * v2 * u3 * u4 - ρ * (r1 ^ 2 - a)
  set k1 := u1 * v2 * v3 * v4 + v1 * u2 * v3 * v4 + v1 * v2 * u3 * v4 + v1 * v2 * v3 * u4 + ρ * a * r1
  set k0 := v1 * v2 * v3 * v4
  have expand : ∀ U V : K[X],
      qForm (C a) (C r2) (C u * U + C v * V) (C w * U + C z * V) - C ρ * qForm (C a) (C r1) U V =
        C k4 * U ^ 4 + C k3 * U ^ 3 * V + C k2 * U ^ 2 * V ^ 2 + C k1 * U * V ^ 3 + C k0 * V ^ 4 := by
    intro U V
    simp only [qForm, k4, k3, k2, k1, k0, u1, v1, u2, v2, u3, v3, u4, v4,
      map_add, map_sub, map_mul, map_pow]
    ring
  have hform : C k4 * dPoly α β ^ 4 + C k3 * dPoly α β ^ 3 * dPoly γ δ +
      C k2 * dPoly α β ^ 2 * dPoly γ δ ^ 2 + C k1 * dPoly α β * dPoly γ δ ^ 3 +
      C k0 * dPoly γ δ ^ 4 = 0 := by
    rw [← expand]
    linear_combination h
  obtain ⟨e4, e3, e2, e1, e0⟩ := bin_quartic_zero hΔ hform
  intro U V
  have hsub := expand U V
  rw [e4, e3, e2, e1, e0] at hsub
  simp only [map_zero, zero_mul, add_zero] at hsub
  linear_combination hsub

theorem quarticEq_eval {a r1 r2 u v w z ρ : K} (h : QuarticEq a r1 r2 u v w z ρ) (x y : K) :
    qForm a r2 (u * x + v * y) (w * x + z * y) = ρ * qForm a r1 x y := by
  have h1 := h (C x) (C y)
  simp only [qForm, ← map_mul, ← map_add, ← map_sub] at h1
  exact C_injective h1

/-- Base case `v = 0` of binary quartic matching: forces `IsSquare ((r1^2 + a)(r2^2 + a) ρ)`. -/
theorem quartic_match_v0 {a r1 r2 u w z ρ : K} (ha : a ≠ 0) (hneg1 : IsSquare (-1 : K))
    (hr1 : r1 ≠ 0) (hr2 : r2 ≠ 0) (hu : u ≠ 0) (hz : z ≠ 0)
    (hq : QuarticEq a r1 r2 u 0 w z ρ) :
    IsSquare ((r1 ^ 2 + a) * (r2 ^ 2 + a) * ρ) := by
  have hU4 := quarticEq_eval hq 1 0
  simp only [qForm, mul_one, mul_zero, add_zero, zero_mul] at hU4
  have hsplit : w = 0 ∨ r2 * u - a * w = 0 ∨ u + r2 * w = 0 := by
    rcases mul_eq_zero.mp hU4 with h1 | h4
    · rcases mul_eq_zero.mp h1 with h12 | h3
      · rcases mul_eq_zero.mp h12 with hu0 | hw0
        · exact absurd hu0 hu
        · exact Or.inl hw0
      · exact Or.inr (Or.inl h3)
    · exact Or.inr (Or.inr h4)
  -- Extract coefficients of `X^3`, `X^2`, `X^1` from `hq X 1`
  have hX := hq X 1
  simp only [qForm, map_zero, add_zero, mul_one] at hX
  rcases hsplit with rfl | h2 | h3
  · -- Choice 1: `w = 0`
    simp only [map_zero, zero_mul, zero_add] at hX
    have hpoly : C (r2 * u ^ 3 * z - ρ * r1) * X ^ 3 +
        C ((r2 ^ 2 - a) * u ^ 2 * z ^ 2 - ρ * (r1 ^ 2 - a)) * X ^ 2 +
        C (-a * r2 * u * z ^ 3 + ρ * a * r1) * X + C 0 = 0 := by
      simp only [map_zero, map_add, map_sub, map_mul, map_pow, map_neg]
      linear_combination hX
    obtain ⟨c3, c2, c1, -⟩ := cubic_coeffs hpoly
    have huz : u ^ 2 = z ^ 2 := by
      have h' : (a * r2 * u * z) * (u ^ 2 - z ^ 2) = 0 := by linear_combination a * c3 + c1
      have hne : a * r2 * u * z ≠ 0 := mul_ne_zero (mul_ne_zero (mul_ne_zero ha hr2) hu) hz
      linear_combination (mul_eq_zero.mp h').resolve_left hne
    have hcases : ∀ ε : K, ε ^ 2 = 1 → z = ε * u →
        IsSquare ((r1 ^ 2 + a) * (r2 ^ 2 + a) * ρ) := by
      intro ε hε hz_eq
      have hfac' : (r1 - ε * r2) * (-(ε * r1 * r2) - a) = 0 := by
        have h0 : u ^ 4 * ((r1 - ε * r2) * (-(ε * r1 * r2) - a)) = 0 := by
          rw [hz_eq] at c3 c2
          linear_combination r1 * c2 - (r1 ^ 2 - a) * c3 + r1 * a * u ^ 4 * hε
        exact (mul_eq_zero.mp h0).resolve_left (pow_ne_zero 4 hu)
      rcases mul_eq_zero.mp hfac' with hr_eq | hr_prod
      · have hr1_eq : r1 = ε * r2 := by linear_combination hr_eq
        have hr_sq : r1 ^ 2 = r2 ^ 2 := by
          rw [hr1_eq]; linear_combination r2 ^ 2 * hε
        have hρ_eq : ρ = u ^ 4 := by
          rw [hz_eq] at c3
          have : r1 * (ρ - u ^ 4) = 0 := by linear_combination -c3 - u ^ 4 * hr_eq
          linear_combination (mul_eq_zero.mp this).resolve_left hr1
        refine ⟨(r1 ^ 2 + a) * u ^ 2, ?_⟩
        rw [hr_sq, hρ_eq]; ring
      · have hprod : ε * r1 * r2 = -a := by linear_combination -hr_prod
        have hid : r1 ^ 4 * ((r1 ^ 2 + a) * (r2 ^ 2 + a) * ρ) =
            (-1) * (a * (r1 ^ 2 + a) * u ^ 2) ^ 2 := by
          rw [hz_eq] at c3
          have h1 : r1 ^ 2 * r2 ^ 2 = a ^ 2 := by
            linear_combination (ε * r1 * r2 - a) * hprod - r1 ^ 2 * r2 ^ 2 * hε
          have h2 : r1 ^ 2 * ρ = -a * u ^ 4 := by
            linear_combination -r1 * c3 + u ^ 4 * hprod
          linear_combination (r1 ^ 2 + a) * (r1 ^ 2 * (r2 ^ 2 + a)) * h2 +
            (r1 ^ 2 + a) * (-a * u ^ 4) * h1
        rcases hneg1 with ⟨I, hI⟩
        refine ⟨I * a * (r1 ^ 2 + a) * u ^ 2 / r1 ^ 2, ?_⟩
        field_simp [hr1]
        linear_combination hid + (a * (r1 ^ 2 + a) * u ^ 2) ^ 2 * hI
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp huz.symm with hpos | hneg
    · exact hcases 1 (by ring) (by linear_combination hpos)
    · exact hcases (-1) (by ring) (by linear_combination hneg)
  · -- Choice 2: `r2 * u - a * w = 0`
    set s := w / r2
    have hw_eq : w = r2 * s := by simp only [s]; field_simp [hr2]
    have hu_eq : u = a * s := by
      have : r2 * (u - a * s) = 0 := by linear_combination h2 + a * hw_eq
      linear_combination (mul_eq_zero.mp this).resolve_left hr2
    have hs : s ≠ 0 := by intro h0; apply hu; rw [hu_eq, h0, mul_zero]
    rw [hu_eq, hw_eq] at hX
    simp only [map_mul] at hX
    have hpoly : C (-a ^ 2 * r2 * (r2 ^ 2 + a) * s ^ 3 * z - ρ * r1) * X ^ 3 +
        C (-a ^ 2 * (2 * r2 ^ 2 + a) * s ^ 2 * z ^ 2 - ρ * (r1 ^ 2 - a)) * X ^ 2 +
        C (-a ^ 2 * r2 * s * z ^ 3 + ρ * a * r1) * X + C 0 = 0 := by
      simp only [map_zero, map_add, map_sub, map_mul, map_pow, map_neg, map_ofNat]
      linear_combination hX
    obtain ⟨c3, c2, c1, -⟩ := cubic_coeffs hpoly
    have hz2 : z ^ 2 = -a * (r2 ^ 2 + a) * s ^ 2 := by
      have h' : (-a ^ 2 * r2 * s * z) * (z ^ 2 + a * (r2 ^ 2 + a) * s ^ 2) = 0 := by
        linear_combination a * c3 + c1
      have hne : -a ^ 2 * r2 * s * z ≠ 0 :=
        mul_ne_zero (mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr (pow_ne_zero 2 ha)) hr2) hs) hz
      linear_combination (mul_eq_zero.mp h').resolve_left hne
    have hρ_sq : (ρ * (r1 ^ 2 + a)) ^ 2 = (a ^ 3 * s ^ 2 * z ^ 2) ^ 2 := by
      linear_combination -(ρ * (r1 ^ 2 - a) - a ^ 2 * (2 * r2 ^ 2 + a) * s ^ 2 * z ^ 2) * c2 -
        4 * a * (ρ * r1 - a ^ 2 * r2 * (r2 ^ 2 + a) * s ^ 3 * z) * c3 +
        (a ^ 4 * (2 * r2 ^ 2 + a) ^ 2 * s ^ 4 * z ^ 2 - a ^ 6 * s ^ 4 * z ^ 2) * hz2
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hρ_sq with hpos | hneg
    · have hid : (r1 ^ 2 + a) * (r2 ^ 2 + a) * ρ = (-1) * (a ^ 2 * s ^ 2 * (r2 ^ 2 + a)) ^ 2 := by
        linear_combination (r2 ^ 2 + a) * hpos + a ^ 3 * s ^ 2 * (r2 ^ 2 + a) * hz2
      rcases hneg1 with ⟨I, hI⟩
      exact ⟨I * (a ^ 2 * s ^ 2 * (r2 ^ 2 + a)), by
        linear_combination hid + (a ^ 2 * s ^ 2 * (r2 ^ 2 + a)) ^ 2 * hI⟩
    · have hid : (r1 ^ 2 + a) * (r2 ^ 2 + a) * ρ = (a ^ 2 * s ^ 2 * (r2 ^ 2 + a)) ^ 2 := by
        linear_combination (r2 ^ 2 + a) * hneg - a ^ 3 * s ^ 2 * (r2 ^ 2 + a) * hz2
      exact ⟨a ^ 2 * s ^ 2 * (r2 ^ 2 + a), by linear_combination hid⟩
  · -- Choice 3: `u + r2 * w = 0`
    have hu_eq : u = -(r2 * w) := by linear_combination h3
    have hw : w ≠ 0 := by rintro rfl; apply hu; simp [hu_eq]
    rw [hu_eq] at hX
    simp only [map_neg, map_mul] at hX
    have hpoly : C (r2 ^ 2 * (r2 ^ 2 + a) * w ^ 3 * z - ρ * r1) * X ^ 3 +
        C (r2 ^ 2 * (r2 ^ 2 + 2 * a) * w ^ 2 * z ^ 2 - ρ * (r1 ^ 2 - a)) * X ^ 2 +
        C (a * r2 ^ 2 * w * z ^ 3 + ρ * a * r1) * X + C 0 = 0 := by
      simp only [map_zero, map_add, map_sub, map_mul, map_pow, map_ofNat]
      linear_combination hX
    obtain ⟨c3, c2, c1, -⟩ := cubic_coeffs hpoly
    have hz2 : z ^ 2 = -(r2 ^ 2 + a) * w ^ 2 := by
      have h' : (a * r2 ^ 2 * w * z) * (z ^ 2 + (r2 ^ 2 + a) * w ^ 2) = 0 := by
        linear_combination a * c3 + c1
      have hne : a * r2 ^ 2 * w * z ≠ 0 :=
        mul_ne_zero (mul_ne_zero (mul_ne_zero ha (pow_ne_zero 2 hr2)) hw) hz
      linear_combination (mul_eq_zero.mp h').resolve_left hne
    have hρ_sq : (ρ * (r1 ^ 2 + a)) ^ 2 = (r2 ^ 4 * w ^ 2 * z ^ 2) ^ 2 := by
      linear_combination -(ρ * (r1 ^ 2 - a) + r2 ^ 2 * (r2 ^ 2 + 2 * a) * w ^ 2 * z ^ 2) * c2 -
        4 * a * (ρ * r1 + r2 ^ 2 * (r2 ^ 2 + a) * w ^ 3 * z) * c3 +
        (r2 ^ 4 * (r2 ^ 2 + 2 * a) ^ 2 * w ^ 4 * z ^ 2 - r2 ^ 8 * w ^ 4 * z ^ 2) * hz2
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hρ_sq with hpos | hneg
    · have hid : (r1 ^ 2 + a) * (r2 ^ 2 + a) * ρ = (-1) * (r2 ^ 2 * w ^ 2 * (r2 ^ 2 + a)) ^ 2 := by
        linear_combination (r2 ^ 2 + a) * hpos + r2 ^ 4 * w ^ 2 * (r2 ^ 2 + a) * hz2
      rcases hneg1 with ⟨I, hI⟩
      exact ⟨I * (r2 ^ 2 * w ^ 2 * (r2 ^ 2 + a)), by
        linear_combination hid + (r2 ^ 2 * w ^ 2 * (r2 ^ 2 + a)) ^ 2 * hI⟩
    · have hid : (r1 ^ 2 + a) * (r2 ^ 2 + a) * ρ = (r2 ^ 2 * w ^ 2 * (r2 ^ 2 + a)) ^ 2 := by
        linear_combination (r2 ^ 2 + a) * hneg - r2 ^ 4 * w ^ 2 * (r2 ^ 2 + a) * hz2
      exact ⟨r2 ^ 2 * w ^ 2 * (r2 ^ 2 + a), by linear_combination hid⟩

/-- Klein four-group symmetry `τ₁(U, V) = (-a V, U)` of `Q_r`. -/
theorem quarticEq_tau1 {a r1 r2 u v w z ρ : K} (hq : QuarticEq a r1 r2 u v w z ρ) :
    QuarticEq a r1 r2 v (-a * u) z (-a * w) (a ^ 2 * ρ) := by
  intro U V
  have h1 := hq (-C a * V) U
  have hL1 : C u * (-C a * V) + C v * U = C v * U + C (-a * u) * V := by
    simp only [map_neg, map_mul]; ring
  have hL2 : C w * (-C a * V) + C z * U = C z * U + C (-a * w) * V := by
    simp only [map_neg, map_mul]; ring
  rw [hL1, hL2] at h1
  rw [h1]
  simp only [qForm, map_pow, map_mul]
  ring

/-- Klein four-group symmetry `τ₂(U, V) = (r1 U - a V, -(U + r1 V))` of `Q_r`. -/
theorem quarticEq_tau2 {a r1 r2 u v w z ρ : K} (hq : QuarticEq a r1 r2 u v w z ρ) :
    QuarticEq a r1 r2 (r1 * u - v) (-a * u - r1 * v) (r1 * w - z) (-a * w - r1 * z)
      ((r1 ^ 2 + a) ^ 2 * ρ) := by
  intro U V
  have h1 := hq (C r1 * U - C a * V) (-(U + C r1 * V))
  have hL1 : C u * (C r1 * U - C a * V) + C v * -(U + C r1 * V) =
      C (r1 * u - v) * U + C (-a * u - r1 * v) * V := by
    simp only [map_sub, map_neg, map_mul]; ring
  have hL2 : C w * (C r1 * U - C a * V) + C z * -(U + C r1 * V) =
      C (r1 * w - z) * U + C (-a * w - r1 * z) * V := by
    simp only [map_sub, map_neg, map_mul]; ring
  rw [hL1, hL2] at h1
  rw [h1]
  simp only [qForm, map_pow, map_add, map_mul]
  ring

/-- General binary quartic matching: reduces via `{1, τ₁, τ₂, τ₁τ₂}` to `v = 0`. -/
theorem quartic_match {a r1 r2 u v w z ρ : K} (ha : a ≠ 0) (hna : ¬ IsSquare (-a))
    (hneg1 : IsSquare (-1 : K)) (hr1 : r1 ≠ 0) (hr2 : r2 ≠ 0) (hdet : u * z - v * w ≠ 0)
    (hρ : ρ ≠ 0) (hq : QuarticEq a r1 r2 u v w z ρ) :
    IsSquare ((r1 ^ 2 + a) * (r2 ^ 2 + a) * ρ) := by
  have hr1a : r1 ^ 2 + a ≠ 0 := by
    intro h0; exact hna ⟨r1, by linear_combination -h0⟩
  have hev := quarticEq_eval hq (-v) u
  have h0L : u * -v + v * u = 0 := by ring
  rw [h0L] at hev
  simp only [qForm, zero_mul] at hev
  have hsplit : v = 0 ∨ u = 0 ∨ -a * u - r1 * v = 0 ∨ v - r1 * u = 0 := by
    have h1 := (mul_eq_zero.mp hev.symm).resolve_left hρ
    rcases mul_eq_zero.mp h1 with h2 | h4
    · rcases mul_eq_zero.mp h2 with h3 | h3'
      · rcases mul_eq_zero.mp h3 with hv | hu
        · exact Or.inl (neg_eq_zero.mp hv)
        · exact Or.inr (Or.inl hu)
      · exact Or.inr (Or.inr (Or.inl (by linear_combination h3')))
    · exact Or.inr (Or.inr (Or.inr (by linear_combination -h4)))
  rcases hsplit with rfl | rfl | hcase3 | hcase4
  · have huz : u * z ≠ 0 := by simpa using hdet
    exact quartic_match_v0 ha hneg1 hr1 hr2 (left_ne_zero_of_mul huz) (right_ne_zero_of_mul huz) hq
  · have hvw : v * w ≠ 0 := by
      intro h0; apply hdet; linear_combination -h0
    have hq1 := quarticEq_tau1 hq
    simp only [mul_zero] at hq1
    have hsq := quartic_match_v0 ha hneg1 hr1 hr2 (left_ne_zero_of_mul hvw)
      (mul_ne_zero (neg_ne_zero.mpr ha) (right_ne_zero_of_mul hvw)) hq1
    have hsq' : IsSquare (a ^ 2 * ((r1 ^ 2 + a) * (r2 ^ 2 + a) * ρ)) := by
      convert hsq using 1; ring
    exact isSquare_of_mul_left (pow_ne_zero 2 ha) ⟨a, by ring⟩ hsq'
  · have hq2 := quarticEq_tau2 hq
    rw [hcase3] at hq2
    have hdet2 : (r1 * u - v) * (-a * w - r1 * z) ≠ 0 := by
      have hid : (r1 * u - v) * (-a * w - r1 * z) = -(r1 ^ 2 + a) * (u * z - v * w) := by
        linear_combination (r1 * w - z) * hcase3
      rw [hid]
      exact mul_ne_zero (neg_ne_zero.mpr hr1a) hdet
    have hsq := quartic_match_v0 ha hneg1 hr1 hr2 (left_ne_zero_of_mul hdet2)
      (right_ne_zero_of_mul hdet2) hq2
    have hsq' : IsSquare ((r1 ^ 2 + a) ^ 2 * ((r1 ^ 2 + a) * (r2 ^ 2 + a) * ρ)) := by
      convert hsq using 1; ring
    exact isSquare_of_mul_left (pow_ne_zero 2 hr1a) ⟨r1 ^ 2 + a, by ring⟩ hsq'
  · -- Apply `τ₁` then `τ₂`: new `(u', v') = (v, -a u)` satisfies `-a u' - r1 v' = -a(v - r1 u) = 0`.
    have hq1 := quarticEq_tau1 hq
    have hq12 := quarticEq_tau2 hq1
    have hzero : -a * v - r1 * (-a * u) = 0 := by linear_combination -a * hcase4
    rw [hzero] at hq12
    have hdet12 : (r1 * v - -a * u) * (-a * z - r1 * (-a * w)) ≠ 0 := by
      have hid : (r1 * v - -a * u) * (-a * z - r1 * (-a * w)) =
          -a * (r1 ^ 2 + a) * (u * z - v * w) := by
        linear_combination (r1 * z - -a * w) * hzero
      rw [hid]
      exact mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr ha) hr1a) hdet
    have hsq := quartic_match_v0 ha hneg1 hr1 hr2 (left_ne_zero_of_mul hdet12)
      (right_ne_zero_of_mul hdet12) hq12
    have hsq' : IsSquare (((r1 ^ 2 + a) * a) ^ 2 * ((r1 ^ 2 + a) * (r2 ^ 2 + a) * ρ)) := by
      convert hsq using 1; ring
    exact isSquare_of_mul_left (pow_ne_zero 2 (mul_ne_zero hr1a ha))
      ⟨(r1 ^ 2 + a) * a, by ring⟩ hsq'

/-- Helper: a single `H`-paired couple `(i, j)` with `C l * (p_i q_i p_j q_j) = C c * W^2`
forces `IsSquare c` (good pairs cancel up to `±1`; bad pairs are impossible by `sqfree_quad_dvd`). -/
theorem nogo_j1728_pair {a α0 β0 γ0 δ0 α1 β1 γ1 δ1 l c : K} {W : K[X]}
    (h2 : (2 : K) ≠ 0) (ha : a ≠ 0) (hneg1 : IsSquare (-1 : K))
    (hΔ0 : α0 * δ0 - β0 * γ0 ≠ 0) (hΔ1 : α1 * δ1 - β1 * γ1 ≠ 0)
    (hH : hPoly a α1 β1 γ1 δ1 = C l * hPoly a α0 β0 γ0 δ0) (hc : c ≠ 0)
    (heq : C l * (dPoly α0 β0 * dPoly γ0 δ0 * (dPoly α1 β1 * dPoly γ1 δ1)) = C c * W ^ 2) :
    IsSquare c := by
  obtain ⟨A, Cc, μ, hμ, hl, hN0, hp1, hq1⟩ := similitude h2 ha hΔ0 hΔ1 hH
  set Δ0 := α0 * δ0 - β0 * γ0
  set p0 := dPoly α0 β0
  set q0 := dPoly γ0 δ0
  by_cases hC0 : Cc = 0
  · subst hC0
    have hA : A ≠ 0 := by rintro rfl; simp at hN0
    have hl' : Δ0 ^ 2 * l = A ^ 2 := by simpa using hl
    have hp1' : C Δ0 * dPoly α1 β1 = C A * p0 := by simpa [p0] using hp1
    have hq1' : C Δ0 * dPoly γ1 δ1 = C (μ * A) * q0 := by simpa [q0] using hq1
    have hsq : C μ * (C (A ^ 2) * p0 * q0) ^ 2 = C c * (C (Δ0 ^ 2) * W) ^ 2 := by
      have hmul := congrArg (C (Δ0 ^ 4) * ·) heq
      have hΔl : C (Δ0 ^ 2) * C l = C (A ^ 2) := by rw [← map_mul, hl']
      have h12 : C (Δ0 ^ 2) * (dPoly α1 β1 * dPoly γ1 δ1) = C (μ * A ^ 2) * (p0 * q0) := by
        calc C (Δ0 ^ 2) * (dPoly α1 β1 * dPoly γ1 δ1)
            = (C Δ0 * dPoly α1 β1) * (C Δ0 * dPoly γ1 δ1) := by rw [map_pow]; ring
          _ = (C A * p0) * (C (μ * A) * q0) := by rw [hp1', hq1']
          _ = C (μ * A ^ 2) * (p0 * q0) := by simp only [map_mul, map_pow]; ring
      calc C μ * (C (A ^ 2) * p0 * q0) ^ 2
          = C (A ^ 2) * (p0 * q0 * (C (μ * A ^ 2) * (p0 * q0))) := by
              simp only [map_mul, map_pow]; ring
        _ = (C (Δ0 ^ 2) * C l) * (p0 * q0 * (C (Δ0 ^ 2) * (dPoly α1 β1 * dPoly γ1 δ1))) := by
              rw [hΔl, h12]
        _ = C (Δ0 ^ 4) * (C l * (p0 * q0 * (dPoly α1 β1 * dPoly γ1 δ1))) := by
              simp only [map_pow]; ring
        _ = C (Δ0 ^ 4) * (C c * W ^ 2) := hmul
        _ = C c * (C (Δ0 ^ 2) * W) ^ 2 := by simp only [map_pow]; ring
    exact isSquare_of_C_mul_sq_eq (by rintro rfl; simp at hμ) (isSquare_of_sq_eq_one hneg1 hμ)
      (mul_ne_zero (mul_ne_zero (C_ne_zero.mpr (pow_ne_zero 2 hA)) (pPoly_ne_zero hΔ0))
        (dPoly_ne_zero hΔ0)) hsq
  · by_cases hA0 : A = 0
    · subst hA0
      have hl' : Δ0 ^ 2 * l = a * Cc ^ 2 := by simpa using hl
      have hp1' : C Δ0 * dPoly α1 β1 = -C (μ * a * Cc) * q0 := by simpa [q0] using hp1
      have hq1' : C Δ0 * dPoly γ1 δ1 = C Cc * p0 := by simpa [p0] using hq1
      have hsq : C (-μ) * (C (a * Cc ^ 2) * p0 * q0) ^ 2 = C c * (C (Δ0 ^ 2) * W) ^ 2 := by
        have hmul := congrArg (C (Δ0 ^ 4) * ·) heq
        have hΔl : C (Δ0 ^ 2) * C l = C (a * Cc ^ 2) := by rw [← map_mul, hl']
        have h12 : C (Δ0 ^ 2) * (dPoly α1 β1 * dPoly γ1 δ1) = C (-μ * a * Cc ^ 2) * (p0 * q0) := by
          calc C (Δ0 ^ 2) * (dPoly α1 β1 * dPoly γ1 δ1)
              = (C Δ0 * dPoly α1 β1) * (C Δ0 * dPoly γ1 δ1) := by rw [map_pow]; ring
            _ = (-C (μ * a * Cc) * q0) * (C Cc * p0) := by rw [hp1', hq1']
            _ = C (-μ * a * Cc ^ 2) * (p0 * q0) := by simp only [map_neg, map_mul, map_pow]; ring
        calc C (-μ) * (C (a * Cc ^ 2) * p0 * q0) ^ 2
            = C (a * Cc ^ 2) * (p0 * q0 * (C (-μ * a * Cc ^ 2) * (p0 * q0))) := by
                simp only [map_neg, map_mul, map_pow]; ring
          _ = (C (Δ0 ^ 2) * C l) * (p0 * q0 * (C (Δ0 ^ 2) * (dPoly α1 β1 * dPoly γ1 δ1))) := by
                rw [hΔl, h12]
          _ = C (Δ0 ^ 4) * (C l * (p0 * q0 * (dPoly α1 β1 * dPoly γ1 δ1))) := by
                simp only [map_pow]; ring
          _ = C (Δ0 ^ 4) * (C c * W ^ 2) := hmul
          _ = C c * (C (Δ0 ^ 2) * W) ^ 2 := by simp only [map_pow]; ring
      have hnegμ : (-μ) ^ 2 = 1 := by linear_combination hμ
      exact isSquare_of_C_mul_sq_eq (by intro h0; rw [h0] at hnegμ; norm_num at hnegμ)
        (isSquare_of_sq_eq_one hneg1 hnegμ)
        (mul_ne_zero (mul_ne_zero (C_ne_zero.mpr (mul_ne_zero ha (pow_ne_zero 2 hC0)))
          (pPoly_ne_zero hΔ0)) (dPoly_ne_zero hΔ0)) hsq
    · -- Bad pair: `A ≠ 0` and `Cc ≠ 0` gives contradiction via `sqfree_quad_dvd`
      exfalso
      have hμ0 : μ ≠ 0 := by rintro rfl; simp at hμ
      set L1 := C 1 * p0 + C 0 * q0
      set L2 := C 0 * p0 + C 1 * q0
      set L3 := C A * p0 + C (-(μ * a * Cc)) * q0
      set L4 := C Cc * p0 + C (μ * A) * q0
      have hL1 : L1 = p0 := by simp [L1]
      have hL2 : L2 = q0 := by simp [L2]
      have hL3 : L3 = C Δ0 * dPoly α1 β1 := by
        simp only [L3, map_neg]; rw [hp1]; ring
      have hL4 : L4 = C Δ0 * dPoly γ1 δ1 := by simp only [L4]; rw [hq1]
      have hbig : C (A ^ 2 + a * Cc ^ 2) * (L1 * L2 * L3 * L4) * 1 =
          C c * (C (Δ0 ^ 2) * W) ^ 2 := by
        have hmul := congrArg (C (Δ0 ^ 4) * ·) heq
        have hΔl : C (Δ0 ^ 2) * C l = C (A ^ 2 + a * Cc ^ 2) := by rw [← map_mul, hl]
        rw [mul_one, hL1, hL2, hL3, hL4]
        calc C (A ^ 2 + a * Cc ^ 2) * (p0 * q0 * (C Δ0 * dPoly α1 β1) * (C Δ0 * dPoly γ1 δ1))
            = (C (Δ0 ^ 2) * C l) * (p0 * q0 * (C Δ0 * dPoly α1 β1) * (C Δ0 * dPoly γ1 δ1)) := by
                rw [hΔl]
          _ = C (Δ0 ^ 4) * (C l * (p0 * q0 * (dPoly α1 β1 * dPoly γ1 δ1))) := by
                simp only [map_pow]; ring
          _ = C (Δ0 ^ 4) * (C c * W ^ 2) := hmul
          _ = C c * (C (Δ0 ^ 2) * W) ^ 2 := by simp only [map_pow]; ring
      have hdvd1 : L1 * L2 * L3 * L4 ∣ 1 := sqfree_quad_dvd hN0 hc
        (linComb_ne_zero hΔ0 (Or.inl one_ne_zero))
        (linComb_ne_zero hΔ0 (Or.inr one_ne_zero))
        (linComb_ne_zero hΔ0 (Or.inl hA0))
        (linComb_ne_zero hΔ0 (Or.inl hC0))
        linComb_natDegree_le linComb_natDegree_le linComb_natDegree_le linComb_natDegree_le
        (isCoprime_linComb hΔ0 (by norm_num))
        (isCoprime_linComb hΔ0 (by
          have : (1 : K) * -(μ * a * Cc) - 0 * A = -(μ * a * Cc) := by ring
          rw [this]; exact neg_ne_zero.mpr (mul_ne_zero (mul_ne_zero hμ0 ha) hC0)))
        (isCoprime_linComb hΔ0 (by
          have : (1 : K) * (μ * A) - 0 * Cc = μ * A := by ring
          rw [this]; exact mul_ne_zero hμ0 hA0))
        (isCoprime_linComb hΔ0 (by
          have : (0 : K) * -(μ * a * Cc) - 1 * A = -A := by ring
          rw [this]; exact neg_ne_zero.mpr hA0))
        (isCoprime_linComb hΔ0 (by
          have : (0 : K) * (μ * A) - 1 * Cc = -Cc := by ring
          rw [this]; exact neg_ne_zero.mpr hC0))
        (isCoprime_linComb hΔ0 (by
          have : A * (μ * A) - -(μ * a * Cc) * Cc = μ * (A ^ 2 + a * Cc ^ 2) := by ring
          rw [this]; exact mul_ne_zero hμ0 hN0))
        hbig
      have hu1 : IsUnit p0 := isUnit_of_dvd_one (dvd_trans ⟨L2 * L3 * L4, by rw [hL1]; ring⟩ hdvd1)
      have hu2 : IsUnit q0 := isUnit_of_dvd_one (dvd_trans ⟨L1 * L3 * L4, by rw [hL2]; ring⟩ hdvd1)
      have hα0 : α0 = 0 := by
        have hdeg : p0.natDegree = 0 := natDegree_eq_zero_of_isUnit hu1
        have h1 := congrArg (coeff · 1) (eq_C_of_natDegree_eq_zero hdeg)
        simpa [p0, dPoly] using h1
      have hγ0 : γ0 = 0 := by
        have hdeg : q0.natDegree = 0 := natDegree_eq_zero_of_isUnit hu2
        have h1 := congrArg (coeff · 1) (eq_C_of_natDegree_eq_zero hdeg)
        simpa [q0, dPoly] using h1
      apply hΔ0; simp only [Δ0, hα0, hγ0]; ring

/-- Helper: two `H`-paired couples `(0, 1)` and `(2, 3)` satisfy `IsSquare c`. -/
theorem nogo_j1728_two_pairs {a : K}
    {α0 β0 γ0 δ0 α1 β1 γ1 δ1 α2 β2 γ2 δ2 α3 β3 γ3 δ3 l1 l2 c : K} {W : K[X]}
    (h2 : (2 : K) ≠ 0) (ha : a ≠ 0) (hna : ¬ IsSquare (-a)) (hneg1 : IsSquare (-1 : K))
    (hΔ0 : α0 * δ0 - β0 * γ0 ≠ 0) (hΔ1 : α1 * δ1 - β1 * γ1 ≠ 0)
    (hΔ2 : α2 * δ2 - β2 * γ2 ≠ 0) (hΔ3 : α3 * δ3 - β3 * γ3 ≠ 0)
    (hH1 : hPoly a α1 β1 γ1 δ1 = C l1 * hPoly a α0 β0 γ0 δ0)
    (hH2 : hPoly a α3 β3 γ3 δ3 = C l2 * hPoly a α2 β2 γ2 δ2)
    (hc : c ≠ 0)
    (heq : C (l1 * l2) * ((dPoly α0 β0 * dPoly γ0 δ0 * (dPoly α1 β1 * dPoly γ1 δ1)) *
      (dPoly α2 β2 * dPoly γ2 δ2 * (dPoly α3 β3 * dPoly γ3 δ3))) = C c * W ^ 2) :
    IsSquare c := by
  obtain ⟨A1, C1, μ1, hμ1, hl1, hN1, hp1, hq1⟩ := similitude h2 ha hΔ0 hΔ1 hH1
  obtain ⟨A2, C2, μ2, hμ2, hl2, hN2, hp3, hq3⟩ := similitude h2 ha hΔ2 hΔ3 hH2
  set Δ0 := α0 * δ0 - β0 * γ0
  set Δ2 := α2 * δ2 - β2 * γ2
  set p0 := dPoly α0 β0; set q0 := dPoly γ0 δ0
  set p1 := dPoly α1 β1; set q1 := dPoly γ1 δ1
  set p2 := dPoly α2 β2; set q2 := dPoly γ2 δ2
  set p3 := dPoly α3 β3; set q3 := dPoly γ3 δ3
  -- Reduction helper when a good pair factors as `C (Δ^4 l) (p q p' q') = C s * P^2`
  have reduce_pair : ∀ {αa βa γa δa αb βb γb δb la s : K} {P : K[X]},
      αa * δa - βa * γa ≠ 0 → αb * δb - βb * γb ≠ 0 →
      hPoly a αb βb γb δb = C la * hPoly a αa βa γa δa →
      s ^ 2 = 1 → P ≠ 0 →
      C s * P ^ 2 * (C la * (dPoly αa βa * dPoly γa δa * (dPoly αb βb * dPoly γb δb))) =
        C c * (C (Δ0 ^ 2 * Δ2 ^ 2) * W) ^ 2 →
      IsSquare c := by
    intro αa βa γa δa αb βb γb δb la s P hΔa hΔb hHab hs hP0 hred
    have hs0 : s ≠ 0 := by rintro rfl; simp at hs
    have hinj := IsFractionRing.injective K[X] (RatFunc K)
    have hP_rf : algebraMap K[X] (RatFunc K) P ≠ 0 := by
      rw [ne_eq, map_eq_zero_iff _ hinj]; exact hP0
    have hrf : algebraMap K[X] (RatFunc K)
        (C la * (dPoly αa βa * dPoly γa δa * (dPoly αb βb * dPoly γb δb))) =
        RatFunc.C (c / s) * (algebraMap K[X] (RatFunc K) (C (Δ0 ^ 2 * Δ2 ^ 2) * W) /
          algebraMap K[X] (RatFunc K) P) ^ 2 := by
      have hmap := congrArg (algebraMap K[X] (RatFunc K)) hred
      simp only [map_mul, map_pow, RatFunc.algebraMap_C] at hmap ⊢
      have hsC : (RatFunc.C s : RatFunc K) ≠ 0 := by
        rw [ne_eq, map_eq_zero_iff _ (RatFunc.C (K := K)).injective]; exact hs0
      rw [map_div₀]
      field_simp [hsC, hP_rf]
      linear_combination hmap
    obtain ⟨W', hW'⟩ := poly_sq_of_ratFunc_sq (div_ne_zero hc hs0) hrf
    have hcs : IsSquare (c / s) := nogo_j1728_pair h2 ha hneg1 hΔa hΔb hHab
      (div_ne_zero hc hs0) hW'
    have hmul : s * (c / s) = c := mul_div_cancel₀ c hs0
    rw [← hmul]
    exact (isSquare_of_sq_eq_one hneg1 hs).mul hcs
  by_cases hC1 : C1 = 0
  · subst hC1
    have hA1 : A1 ≠ 0 := by rintro rfl; simp at hN1
    have hl1' : Δ0 ^ 2 * l1 = A1 ^ 2 := by simpa using hl1
    have hp1' : C Δ0 * p1 = C A1 * p0 := by simpa [p0, p1] using hp1
    have hq1' : C Δ0 * q1 = C (μ1 * A1) * q0 := by simpa [q0, q1] using hq1
    refine reduce_pair hΔ2 hΔ3 hH2 hμ1
      (mul_ne_zero (C_ne_zero.mpr (mul_ne_zero (pow_ne_zero 2 hA1) (pow_ne_zero 2 hΔ2)))
        (mul_ne_zero (pPoly_ne_zero hΔ0) (dPoly_ne_zero hΔ0))) ?_
    have hmul := congrArg (C (Δ0 ^ 4 * Δ2 ^ 4) * ·) heq
    have hΔl1 : C (Δ0 ^ 2) * C l1 = C (A1 ^ 2) := by rw [← map_mul, hl1']
    have h12 : C (Δ0 ^ 2) * (p1 * q1) = C (μ1 * A1 ^ 2) * (p0 * q0) := by
      calc C (Δ0 ^ 2) * (p1 * q1) = (C Δ0 * p1) * (C Δ0 * q1) := by rw [map_pow]; ring
        _ = (C A1 * p0) * (C (μ1 * A1) * q0) := by rw [hp1', hq1']
        _ = C (μ1 * A1 ^ 2) * (p0 * q0) := by simp only [map_mul, map_pow]; ring
    calc C μ1 * (C (A1 ^ 2 * Δ2 ^ 2) * (p0 * q0)) ^ 2 * (C l2 * (p2 * q2 * (p3 * q3)))
        = C (Δ2 ^ 4) * ((C (Δ0 ^ 2) * C l1) * (p0 * q0 * (C (Δ0 ^ 2) * (p1 * q1))) *
            (C l2 * (p2 * q2 * (p3 * q3)))) := by
            rw [hΔl1, h12]; simp only [map_mul, map_pow]; ring
      _ = C (Δ0 ^ 4 * Δ2 ^ 4) * (C (l1 * l2) * ((p0 * q0 * (p1 * q1)) * (p2 * q2 * (p3 * q3)))) := by
            simp only [map_mul, map_pow]; ring
      _ = C (Δ0 ^ 4 * Δ2 ^ 4) * (C c * W ^ 2) := hmul
      _ = C c * (C (Δ0 ^ 2 * Δ2 ^ 2) * W) ^ 2 := by simp only [map_mul, map_pow]; ring
  by_cases hA1 : A1 = 0
  · subst hA1
    have hl1' : Δ0 ^ 2 * l1 = a * C1 ^ 2 := by simpa using hl1
    have hp1' : C Δ0 * p1 = -C (μ1 * a * C1) * q0 := by simpa [q0, p1] using hp1
    have hq1' : C Δ0 * q1 = C C1 * p0 := by simpa [p0, q1] using hq1
    refine reduce_pair (s := -μ1) hΔ2 hΔ3 hH2 (by linear_combination hμ1)
      (mul_ne_zero (C_ne_zero.mpr (mul_ne_zero (mul_ne_zero ha (pow_ne_zero 2 hC1))
        (pow_ne_zero 2 hΔ2))) (mul_ne_zero (pPoly_ne_zero hΔ0) (dPoly_ne_zero hΔ0))) ?_
    have hmul := congrArg (C (Δ0 ^ 4 * Δ2 ^ 4) * ·) heq
    have hΔl1 : C (Δ0 ^ 2) * C l1 = C (a * C1 ^ 2) := by rw [← map_mul, hl1']
    have h12 : C (Δ0 ^ 2) * (p1 * q1) = C (-μ1 * a * C1 ^ 2) * (p0 * q0) := by
      calc C (Δ0 ^ 2) * (p1 * q1) = (C Δ0 * p1) * (C Δ0 * q1) := by rw [map_pow]; ring
        _ = (-C (μ1 * a * C1) * q0) * (C C1 * p0) := by rw [hp1', hq1']
        _ = C (-μ1 * a * C1 ^ 2) * (p0 * q0) := by simp only [map_neg, map_mul, map_pow]; ring
    calc C (-μ1) * (C (a * C1 ^ 2 * Δ2 ^ 2) * (p0 * q0)) ^ 2 * (C l2 * (p2 * q2 * (p3 * q3)))
        = C (Δ2 ^ 4) * ((C (Δ0 ^ 2) * C l1) * (p0 * q0 * (C (Δ0 ^ 2) * (p1 * q1))) *
            (C l2 * (p2 * q2 * (p3 * q3)))) := by
            rw [hΔl1, h12]; simp only [map_neg, map_mul, map_pow]; ring
      _ = C (Δ0 ^ 4 * Δ2 ^ 4) * (C (l1 * l2) * ((p0 * q0 * (p1 * q1)) * (p2 * q2 * (p3 * q3)))) := by
            simp only [map_mul, map_pow]; ring
      _ = C (Δ0 ^ 4 * Δ2 ^ 4) * (C c * W ^ 2) := hmul
      _ = C c * (C (Δ0 ^ 2 * Δ2 ^ 2) * W) ^ 2 := by simp only [map_mul, map_pow]; ring
  by_cases hC2 : C2 = 0
  · subst hC2
    have hA2 : A2 ≠ 0 := by rintro rfl; simp at hN2
    have hl2' : Δ2 ^ 2 * l2 = A2 ^ 2 := by simpa using hl2
    have hp3' : C Δ2 * p3 = C A2 * p2 := by simpa [p2, p3] using hp3
    have hq3' : C Δ2 * q3 = C (μ2 * A2) * q2 := by simpa [q2, q3] using hq3
    refine reduce_pair hΔ0 hΔ1 hH1 hμ2
      (mul_ne_zero (C_ne_zero.mpr (mul_ne_zero (pow_ne_zero 2 hA2) (pow_ne_zero 2 hΔ0)))
        (mul_ne_zero (pPoly_ne_zero hΔ2) (dPoly_ne_zero hΔ2))) ?_
    have hmul := congrArg (C (Δ0 ^ 4 * Δ2 ^ 4) * ·) heq
    have hΔl2 : C (Δ2 ^ 2) * C l2 = C (A2 ^ 2) := by rw [← map_mul, hl2']
    have h34 : C (Δ2 ^ 2) * (p3 * q3) = C (μ2 * A2 ^ 2) * (p2 * q2) := by
      calc C (Δ2 ^ 2) * (p3 * q3) = (C Δ2 * p3) * (C Δ2 * q3) := by rw [map_pow]; ring
        _ = (C A2 * p2) * (C (μ2 * A2) * q2) := by rw [hp3', hq3']
        _ = C (μ2 * A2 ^ 2) * (p2 * q2) := by simp only [map_mul, map_pow]; ring
    calc C μ2 * (C (A2 ^ 2 * Δ0 ^ 2) * (p2 * q2)) ^ 2 * (C l1 * (p0 * q0 * (p1 * q1)))
        = C (Δ0 ^ 4) * ((C (Δ2 ^ 2) * C l2) * (p2 * q2 * (C (Δ2 ^ 2) * (p3 * q3))) *
            (C l1 * (p0 * q0 * (p1 * q1)))) := by
            rw [hΔl2, h34]; simp only [map_mul, map_pow]; ring
      _ = C (Δ0 ^ 4 * Δ2 ^ 4) * (C (l1 * l2) * ((p0 * q0 * (p1 * q1)) * (p2 * q2 * (p3 * q3)))) := by
            simp only [map_mul, map_pow]; ring
      _ = C (Δ0 ^ 4 * Δ2 ^ 4) * (C c * W ^ 2) := hmul
      _ = C c * (C (Δ0 ^ 2 * Δ2 ^ 2) * W) ^ 2 := by simp only [map_mul, map_pow]; ring
  by_cases hA2 : A2 = 0
  · subst hA2
    have hl2' : Δ2 ^ 2 * l2 = a * C2 ^ 2 := by simpa using hl2
    have hp3' : C Δ2 * p3 = -C (μ2 * a * C2) * q2 := by simpa [q2, p3] using hp3
    have hq3' : C Δ2 * q3 = C C2 * p2 := by simpa [p2, q3] using hq3
    refine reduce_pair (s := -μ2) hΔ0 hΔ1 hH1 (by linear_combination hμ2)
      (mul_ne_zero (C_ne_zero.mpr (mul_ne_zero (mul_ne_zero ha (pow_ne_zero 2 hC2))
        (pow_ne_zero 2 hΔ0))) (mul_ne_zero (pPoly_ne_zero hΔ2) (dPoly_ne_zero hΔ2))) ?_
    have hmul := congrArg (C (Δ0 ^ 4 * Δ2 ^ 4) * ·) heq
    have hΔl2 : C (Δ2 ^ 2) * C l2 = C (a * C2 ^ 2) := by rw [← map_mul, hl2']
    have h34 : C (Δ2 ^ 2) * (p3 * q3) = C (-μ2 * a * C2 ^ 2) * (p2 * q2) := by
      calc C (Δ2 ^ 2) * (p3 * q3) = (C Δ2 * p3) * (C Δ2 * q3) := by rw [map_pow]; ring
        _ = (-C (μ2 * a * C2) * q2) * (C C2 * p2) := by rw [hp3', hq3']
        _ = C (-μ2 * a * C2 ^ 2) * (p2 * q2) := by simp only [map_neg, map_mul, map_pow]; ring
    calc C (-μ2) * (C (a * C2 ^ 2 * Δ0 ^ 2) * (p2 * q2)) ^ 2 * (C l1 * (p0 * q0 * (p1 * q1)))
        = C (Δ0 ^ 4) * ((C (Δ2 ^ 2) * C l2) * (p2 * q2 * (C (Δ2 ^ 2) * (p3 * q3))) *
            (C l1 * (p0 * q0 * (p1 * q1)))) := by
            rw [hΔl2, h34]; simp only [map_neg, map_mul, map_pow]; ring
      _ = C (Δ0 ^ 4 * Δ2 ^ 4) * (C (l1 * l2) * ((p0 * q0 * (p1 * q1)) * (p2 * q2 * (p3 * q3)))) := by
            simp only [map_mul, map_pow]; ring
      _ = C (Δ0 ^ 4 * Δ2 ^ 4) * (C c * W ^ 2) := hmul
      _ = C c * (C (Δ0 ^ 2 * Δ2 ^ 2) * W) ^ 2 := by simp only [map_mul, map_pow]; ring
  -- Both pairs are bad: `A1, C1, A2, C2` are all nonzero!
  have hμ10 : μ1 ≠ 0 := by rintro rfl; simp at hμ1
  have hμ20 : μ2 ≠ 0 := by rintro rfl; simp at hμ2
  set r1 := μ1 * A1 / C1
  set r2 := μ2 * A2 / C2
  have hr1 : r1 ≠ 0 := div_ne_zero (mul_ne_zero hμ10 hA1) hC1
  have hr2 : r2 ≠ 0 := div_ne_zero (mul_ne_zero hμ20 hA2) hC2
  have hr1a : r1 ^ 2 + a ≠ 0 := fun h0 => hna ⟨r1, by linear_combination -h0⟩
  have hr2a : r2 ^ 2 + a ≠ 0 := fun h0 => hna ⟨r2, by linear_combination -h0⟩
  have hμA1 : μ1 * A1 = C1 * r1 := by simp only [r1]; exact (mul_div_cancel₀ _ hC1).symm
  have hμA2 : μ2 * A2 = C2 * r2 := by simp only [r2]; exact (mul_div_cancel₀ _ hC2).symm
  have hA1_eq : A1 = μ1 * C1 * r1 := by linear_combination μ1 * hμA1 - A1 * hμ1
  have hA2_eq : A2 = μ2 * C2 * r2 := by linear_combination μ2 * hμA2 - A2 * hμ2
  have hN1_eq : A1 ^ 2 + a * C1 ^ 2 = C1 ^ 2 * (r1 ^ 2 + a) := by
    rw [hA1_eq]; linear_combination C1 ^ 2 * r1 ^ 2 * hμ1
  have hN2_eq : A2 ^ 2 + a * C2 ^ 2 = C2 ^ 2 * (r2 ^ 2 + a) := by
    rw [hA2_eq]; linear_combination C2 ^ 2 * r2 ^ 2 * hμ2
  set F1 := qForm (C a) (C r1) p0 q0
  set F2 := qForm (C a) (C r2) p2 q2
  have hQ1 : C (Δ0 ^ 2) * (p0 * q0 * (p1 * q1)) = C (μ1 * C1 ^ 2) * F1 := by
    have h12 : C (Δ0 ^ 2) * (p1 * q1) =
        C (μ1 * C1 ^ 2) * ((C r1 * p0 - C a * q0) * (p0 + C r1 * q0)) := by
      calc C (Δ0 ^ 2) * (p1 * q1) = (C Δ0 * p1) * (C Δ0 * q1) := by rw [map_pow]; ring
        _ = (C A1 * p0 - C (μ1 * a * C1) * q0) * (C C1 * p0 + C (μ1 * A1) * q0) := by
            rw [hp1, hq1]
        _ = C (μ1 * C1 ^ 2) * ((C r1 * p0 - C a * q0) * (p0 + C r1 * q0)) := by
            rw [hμA1, hA1_eq]; simp only [map_mul, map_pow]; ring
    simp only [F1, qForm]
    calc C (Δ0 ^ 2) * (p0 * q0 * (p1 * q1)) = p0 * q0 * (C (Δ0 ^ 2) * (p1 * q1)) := by ring
      _ = C (μ1 * C1 ^ 2) * (p0 * q0 * (C r1 * p0 - C a * q0) * (p0 + C r1 * q0)) := by
          rw [h12]; ring
  have hQ2 : C (Δ2 ^ 2) * (p2 * q2 * (p3 * q3)) = C (μ2 * C2 ^ 2) * F2 := by
    have h34 : C (Δ2 ^ 2) * (p3 * q3) =
        C (μ2 * C2 ^ 2) * ((C r2 * p2 - C a * q2) * (p2 + C r2 * q2)) := by
      calc C (Δ2 ^ 2) * (p3 * q3) = (C Δ2 * p3) * (C Δ2 * q3) := by rw [map_pow]; ring
        _ = (C A2 * p2 - C (μ2 * a * C2) * q2) * (C C2 * p2 + C (μ2 * A2) * q2) := by
            rw [hp3, hq3]
        _ = C (μ2 * C2 ^ 2) * ((C r2 * p2 - C a * q2) * (p2 + C r2 * q2)) := by
            rw [hμA2, hA2_eq]; simp only [map_mul, map_pow]; ring
    simp only [F2, qForm]
    calc C (Δ2 ^ 2) * (p2 * q2 * (p3 * q3)) = p2 * q2 * (C (Δ2 ^ 2) * (p3 * q3)) := by ring
      _ = C (μ2 * C2 ^ 2) * (p2 * q2 * (C r2 * p2 - C a * q2) * (p2 + C r2 * q2)) := by
          rw [h34]; ring
  set Λ := μ1 * μ2 * (C1 * C2) ^ 4 * ((r1 ^ 2 + a) * (r2 ^ 2 + a))
  have hΛ0 : Λ ≠ 0 := mul_ne_zero (mul_ne_zero (mul_ne_zero hμ10 hμ20)
    (pow_ne_zero 4 (mul_ne_zero hC1 hC2))) (mul_ne_zero hr1a hr2a)
  have hF12 : C Λ * F1 * F2 = C c * (C (Δ0 ^ 2 * Δ2 ^ 2) * W) ^ 2 := by
    have hmul := congrArg (C (Δ0 ^ 4 * Δ2 ^ 4) * ·) heq
    have hΔl1 : C (Δ0 ^ 2) * C l1 = C (C1 ^ 2 * (r1 ^ 2 + a)) := by
      rw [← map_mul, hl1, hN1_eq]
    have hΔl2 : C (Δ2 ^ 2) * C l2 = C (C2 ^ 2 * (r2 ^ 2 + a)) := by
      rw [← map_mul, hl2, hN2_eq]
    calc C Λ * F1 * F2
        = (C (C1 ^ 2 * (r1 ^ 2 + a)) * C (C2 ^ 2 * (r2 ^ 2 + a))) *
            ((C (μ1 * C1 ^ 2) * F1) * (C (μ2 * C2 ^ 2) * F2)) := by
            simp only [Λ, map_mul, map_pow, map_add]; ring
      _ = ((C (Δ0 ^ 2) * C l1) * (C (Δ2 ^ 2) * C l2)) *
            ((C (Δ0 ^ 2) * (p0 * q0 * (p1 * q1))) * (C (Δ2 ^ 2) * (p2 * q2 * (p3 * q3)))) := by
            rw [hΔl1, hΔl2, hQ1, hQ2]
      _ = C (Δ0 ^ 4 * Δ2 ^ 4) * (C (l1 * l2) * ((p0 * q0 * (p1 * q1)) * (p2 * q2 * (p3 * q3)))) := by
            simp only [map_mul, map_pow]; ring
      _ = C (Δ0 ^ 4 * Δ2 ^ 4) * (C c * W ^ 2) := hmul
      _ = C c * (C (Δ0 ^ 2 * Δ2 ^ 2) * W) ^ 2 := by simp only [map_mul, map_pow]; ring
  -- Both `F1` and `F2` are square-free products of four pairwise coprime degree-≤ 1 factors
  have qForm_dvd : ∀ {αx βx γx δx rx : K} {G : K[X]},
      αx * δx - βx * γx ≠ 0 → rx ≠ 0 → rx ^ 2 + a ≠ 0 →
      C Λ * qForm (C a) (C rx) (dPoly αx βx) (dPoly γx δx) * G =
        C c * (C (Δ0 ^ 2 * Δ2 ^ 2) * W) ^ 2 →
      qForm (C a) (C rx) (dPoly αx βx) (dPoly γx δx) ∣ G := by
    intro αx βx γx δx rx G hΔx hrx hrxa hG
    set px := dPoly αx βx; set qx := dPoly γx δx
    have hrew : qForm (C a) (C rx) px qx =
        (C 1 * px + C 0 * qx) * (C 0 * px + C 1 * qx) *
          (C rx * px + C (-a) * qx) * (C 1 * px + C rx * qx) := by
      simp only [qForm, map_one, map_zero, map_neg]; ring
    rw [hrew] at hG ⊢
    exact sqfree_quad_dvd hΛ0 hc
      (linComb_ne_zero hΔx (Or.inl one_ne_zero))
      (linComb_ne_zero hΔx (Or.inr one_ne_zero))
      (linComb_ne_zero hΔx (Or.inl hrx))
      (linComb_ne_zero hΔx (Or.inl one_ne_zero))
      linComb_natDegree_le linComb_natDegree_le linComb_natDegree_le linComb_natDegree_le
      (isCoprime_linComb hΔx (by norm_num))
      (isCoprime_linComb hΔx (by
        have : (1 : K) * -a - 0 * rx = -a := by ring
        rw [this]; exact neg_ne_zero.mpr ha))
      (isCoprime_linComb hΔx (by
        have : (1 : K) * rx - 0 * 1 = rx := by ring
        rw [this]; exact hrx))
      (isCoprime_linComb hΔx (by
        have : (0 : K) * -a - 1 * rx = -rx := by ring
        rw [this]; exact neg_ne_zero.mpr hrx))
      (isCoprime_linComb hΔx (by
        have : (0 : K) * rx - 1 * 1 = -1 := by ring
        rw [this]; exact neg_ne_zero.mpr one_ne_zero))
      (isCoprime_linComb hΔx (by
        have : rx * rx - -a * 1 = rx ^ 2 + a := by ring
        rw [this]; exact hrxa))
      hG
  have hF1_ne : F1 ≠ 0 := by
    have hrew : F1 = (C 1 * p0 + C 0 * q0) * (C 0 * p0 + C 1 * q0) *
        (C r1 * p0 + C (-a) * q0) * (C 1 * p0 + C r1 * q0) := by
      simp only [F1, qForm, map_one, map_zero, map_neg]; ring
    rw [hrew]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (linComb_ne_zero hΔ0 (Or.inl one_ne_zero))
      (linComb_ne_zero hΔ0 (Or.inr one_ne_zero)))
      (linComb_ne_zero hΔ0 (Or.inl hr1)))
      (linComb_ne_zero hΔ0 (Or.inl one_ne_zero))
  have hdvd12 : F1 ∣ F2 := qForm_dvd hΔ0 hr1 hr1a hF12
  have hdvd21 : F2 ∣ F1 := qForm_dvd hΔ2 hr2 hr2a (by linear_combination hF12)
  obtain ⟨U1, hU1⟩ := hdvd12
  obtain ⟨U2, hU2⟩ := hdvd21
  have hU_unit : U1 * U2 = 1 := by
    apply mul_left_cancel₀ hF1_ne
    calc F1 * (U1 * U2) = (F1 * U1) * U2 := by ring
      _ = F1 * 1 := by rw [← hU1, ← hU2, mul_one]
  have hU1_deg : U1.natDegree = 0 :=
    natDegree_eq_zero_of_isUnit ⟨⟨U1, U2, hU_unit, by rw [mul_comm]; exact hU_unit⟩, rfl⟩
  set κ := U1.coeff 0
  have hU1_eq : U1 = C κ := eq_C_of_natDegree_eq_zero hU1_deg
  have hκ0 : κ ≠ 0 := by
    intro h0; rw [hU1_eq, h0, map_zero, zero_mul] at hU_unit; exact zero_ne_one hU_unit
  have hF2_eq : F2 = C κ * F1 := by rw [hU1, hU1_eq, mul_comm]
  -- Express `(p2, q2)` in the basis `(p0, q0)` and apply binary quartic matching
  set u := α2 * δ0 - β2 * γ0
  set v := β2 * α0 - α2 * β0
  set w := γ2 * δ0 - δ2 * γ0
  set z := δ2 * α0 - γ2 * β0
  have hp2_lin : C Δ0 * p2 = C u * p0 + C v * q0 := by
    simp only [p2, p0, q0, dPoly, u, v, Δ0, map_sub, map_mul]; ring
  have hq2_lin : C Δ0 * q2 = C w * p0 + C z * q0 := by
    simp only [q2, p0, q0, dPoly, w, z, Δ0, map_sub, map_mul]; ring
  have hdet_uz : u * z - v * w ≠ 0 := by
    have : u * z - v * w = Δ0 * Δ2 := by simp only [u, v, w, z, Δ0, Δ2]; ring
    rw [this]; exact mul_ne_zero hΔ0 hΔ2
  set ρ := Δ0 ^ 4 * κ
  have hρ0 : ρ ≠ 0 := mul_ne_zero (pow_ne_zero 4 hΔ0) hκ0
  have hQ_match : QuarticEq a r1 r2 u v w z ρ := by
    apply quarticEq_of_poly hΔ0
    rw [← hp2_lin, ← hq2_lin]
    have hscale : qForm (C a) (C r2) (C Δ0 * p2) (C Δ0 * q2) = C (Δ0 ^ 4) * F2 := by
      simp only [F2, qForm, map_pow]; ring
    rw [hscale, hF2_eq]
    simp only [ρ, F1, map_mul]
    ring
  have hcore : IsSquare ((r1 ^ 2 + a) * (r2 ^ 2 + a) * ρ) :=
    quartic_match ha hna hneg1 hr1 hr2 hdet_uz hρ0 hQ_match
  have hΛκ_sq : IsSquare (Λ * κ) := by
    have hmul : Δ0 ^ 4 * (Λ * κ) =
        (μ1 * μ2) * ((C1 * C2) ^ 2) ^ 2 * ((r1 ^ 2 + a) * (r2 ^ 2 + a) * ρ) := by
      simp only [Λ, ρ]; ring
    have hRHS_sq : IsSquare (Δ0 ^ 4 * (Λ * κ)) := by
      rw [hmul]
      exact (((isSquare_of_sq_eq_one hneg1 hμ1).mul (isSquare_of_sq_eq_one hneg1 hμ2)).mul
        ⟨(C1 * C2) ^ 2, by ring⟩).mul hcore
    exact isSquare_of_mul_left (pow_ne_zero 4 hΔ0) ⟨Δ0 ^ 2, by ring⟩ hRHS_sq
  have hfinal : C (Λ * κ) * F1 ^ 2 = C c * (C (Δ0 ^ 2 * Δ2 ^ 2) * W) ^ 2 := by
    rw [hF2_eq] at hF12
    rw [map_mul]
    linear_combination hF12
  exact isSquare_of_C_mul_sq_eq (mul_ne_zero hΛ0 hκ0) hΛκ_sq hF1_ne hfinal

/-- Lift a `RatFunc K` product identity for `M_i^3 + a M_i` to `K[X]`, together with
non-divisibility of the linear product by each irreducible quadratic `H_i`. -/
theorem nogo_j1728_lift {a : K} (hna : ¬ IsSquare (-a)) {m : ℕ} (α β γ δ : Fin m → K)
    (hΔ : ∀ i, α i * δ i - β i * γ i ≠ 0) {c : K} (hc : c ≠ 0) {R : RatFunc K}
    (h : ∏ i, (ratMob (α i) (β i) (γ i) (δ i) ^ 3 + RatFunc.C a * ratMob (α i) (β i) (γ i) (δ i)) =
      RatFunc.C c * R ^ 2) :
    (∃ W : K[X],
      C (1 : K) * (∏ i ∈ (Finset.univ : Finset (Fin m)), hPoly a (α i) (β i) (γ i) (δ i)) *
        (∏ i : Fin m, (dPoly (α i) (β i) * dPoly (γ i) (δ i))) = C c * W ^ 2) ∧
    (∀ i, ¬ hPoly a (α i) (β i) (γ i) (δ i) ∣
      ∏ k : Fin m, (dPoly (α k) (β k) * dPoly (γ k) (δ k))) := by
  set p := fun i => dPoly (α i) (β i)
  set q := fun i => dPoly (γ i) (δ i)
  set H := fun i => hPoly a (α i) (β i) (γ i) (δ i)
  set L := ∏ i : Fin m, (p i * q i)
  have hprod : ∏ i : Fin m,
        (ratMob (α i) (β i) (γ i) (δ i) ^ 3 + RatFunc.C a * ratMob (α i) (β i) (γ i) (δ i)) =
      algebraMap K[X] (RatFunc K) ((∏ i : Fin m, H i) * L) /
        algebraMap K[X] (RatFunc K) (∏ i : Fin m, q i ^ 2) ^ 2 := by
    have hnum : (∏ i : Fin m, H i) * L = ∏ i : Fin m, (p i * q i * H i) := by
      simp only [L, ← Finset.prod_mul_distrib]
      exact Finset.prod_congr rfl fun _ _ => by ring
    rw [hnum, map_prod, map_prod, ← Finset.prod_pow, ← Finset.prod_div_distrib]
    exact Finset.prod_congr rfl fun i _ => ratMob_cube_add_mul a (hΔ i)
  have hinj := IsFractionRing.injective K[X] (RatFunc K)
  have hQs : algebraMap K[X] (RatFunc K) (∏ i : Fin m, q i ^ 2) ≠ 0 := by
    rw [ne_eq, map_eq_zero_iff _ hinj]
    exact Finset.prod_ne_zero_iff.mpr fun i _ => pow_ne_zero 2 (dPoly_ne_zero (hΔ i))
  rw [hprod, div_eq_iff (pow_ne_zero 2 hQs)] at h
  have hrf : algebraMap K[X] (RatFunc K) ((∏ i : Fin m, H i) * L) =
      RatFunc.C c * (R * algebraMap K[X] (RatFunc K) (∏ i : Fin m, q i ^ 2)) ^ 2 := by
    rw [h]; ring
  obtain ⟨W, hW⟩ := poly_sq_of_ratFunc_sq hc hrf
  refine ⟨⟨W, by simpa only [map_one, one_mul] using hW⟩, ?_⟩
  intro i hdvd
  have hprime : Prime (H i) := (hPoly_irreducible hna (hΔ i)).prime
  obtain ⟨k, -, hk⟩ := (hprime.dvd_finsetProd_iff _).mp hdvd
  rcases hprime.dvd_or_dvd hk with hp | hq
  · exact hPoly_not_dvd_deg_le_one hna (hΔ i) (pPoly_ne_zero (hΔ k)) (dPoly_natDegree_le _ _) hp
  · exact hPoly_not_dvd_deg_le_one hna (hΔ i) (dPoly_ne_zero (hΔ k)) (dPoly_natDegree_le _ _) hq

/-- **Theorem 6 (i).** For `char K ≠ 2`, `a ≠ 0`, `-a` nonsquare, `-1` square, and `m ≤ 4`,
any identity `∏_{i < m} (M_i^3 + a M_i) = c R^2` in `K(X)` forces `IsSquare c`. -/
theorem nogo_j1728 (hK2 : ringChar K ≠ 2) {a : K} (ha : a ≠ 0) (hna : ¬ IsSquare (-a))
    (hneg1 : IsSquare (-1 : K)) {m : ℕ} (hm : m ≤ 4) (α β γ δ : Fin m → K)
    (hΔ : ∀ i, α i * δ i - β i * γ i ≠ 0) (c : K) (R : RatFunc K)
    (h : ∏ i, (ratMob (α i) (β i) (γ i) (δ i) ^ 3 + RatFunc.C a * ratMob (α i) (β i) (γ i) (δ i)) =
      RatFunc.C c * R ^ 2) :
    IsSquare c := by
  by_cases hc : c = 0
  · exact ⟨0, by simp [hc]⟩
  have h2 : (2 : K) ≠ 0 := two_ne_zero_of_ringChar hK2
  have hm_cases : m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4 := by omega
  rcases hm_cases with rfl | rfl | rfl | rfl | rfl
  · -- `m = 0`
    obtain ⟨⟨W, hW1⟩, -⟩ := nogo_j1728_lift hna α β γ δ hΔ hc h
    simp only [Finset.univ_eq_empty, Finset.prod_empty, mul_one] at hW1
    exact isSquare_of_C_mul_sq_eq one_ne_zero IsSquare.one one_ne_zero (by simpa using hW1)
  · -- `m = 1`
    obtain ⟨⟨W, hW1⟩, hH_not_dvd_L⟩ := nogo_j1728_lift hna α β γ δ hΔ hc h
    obtain ⟨j, -, hji, -⟩ := hPoly_partner_step hna α β γ δ hΔ (Finset.mem_univ (0 : Fin 1))
      hH_not_dvd_L one_ne_zero hc hW1
    exact absurd (Subsingleton.elim j 0) hji
  · -- `m = 2`
    obtain ⟨⟨W, hW1⟩, hH_not_dvd_L⟩ := nogo_j1728_lift hna α β γ δ hΔ hc h
    obtain ⟨j, -, hji, l, -, hHj, W', hW'⟩ :=
      hPoly_partner_step hna α β γ δ hΔ (Finset.mem_univ (0 : Fin 2))
        hH_not_dvd_L one_ne_zero hc hW1
    have hj1 : j = 1 := by fin_cases j <;> simp_all
    subst hj1
    have her : ((Finset.univ : Finset (Fin 2)).erase 0).erase 1 = ∅ := by decide
    rw [her, Finset.prod_empty, mul_one, one_mul, Fin.prod_univ_two] at hW'
    exact nogo_j1728_pair h2 ha hneg1 (hΔ 0) (hΔ 1) hHj hc hW'
  · -- `m = 3`
    obtain ⟨⟨W, hW1⟩, hH_not_dvd_L⟩ := nogo_j1728_lift hna α β γ δ hΔ hc h
    obtain ⟨j, -, hji, l, hl0, -, W', hW'⟩ :=
      hPoly_partner_step hna α β γ δ hΔ (Finset.mem_univ (0 : Fin 3))
        hH_not_dvd_L one_ne_zero hc hW1
    set s1 := ((Finset.univ : Finset (Fin 3)).erase 0).erase j
    have hs1_card : s1.card = 1 := by
      have hj_mem : j ∈ (Finset.univ : Finset (Fin 3)).erase 0 :=
        Finset.mem_erase.mpr ⟨hji, Finset.mem_univ j⟩
      rw [Finset.card_erase_of_mem hj_mem, Finset.card_erase_of_mem (Finset.mem_univ _),
        Finset.card_univ, Fintype.card_fin]
    obtain ⟨k, hk_eq⟩ := Finset.card_eq_one.mp hs1_card
    have hk_mem : k ∈ s1 := by rw [hk_eq]; exact Finset.mem_singleton_self k
    obtain ⟨j2, hj2_mem, hj2k, -⟩ :=
      hPoly_partner_step hna α β γ δ hΔ hk_mem hH_not_dvd_L (mul_ne_zero one_ne_zero hl0) hc hW'
    rw [hk_eq, Finset.mem_singleton] at hj2_mem
    exact absurd hj2_mem hj2k
  · -- `m = 4`
    obtain ⟨⟨W, hW1⟩, hH_not_dvd_L⟩ := nogo_j1728_lift hna α β γ δ hΔ hc h
    obtain ⟨j, -, hji, l1, hl10, hHj, W1, hW1'⟩ :=
      hPoly_partner_step hna α β γ δ hΔ (Finset.mem_univ (0 : Fin 4))
        hH_not_dvd_L one_ne_zero hc hW1
    set s1 := ((Finset.univ : Finset (Fin 4)).erase 0).erase j
    have hj_mem : j ∈ (Finset.univ : Finset (Fin 4)).erase 0 :=
      Finset.mem_erase.mpr ⟨hji, Finset.mem_univ j⟩
    have hs1_card : s1.card = 2 := by
      rw [Finset.card_erase_of_mem hj_mem, Finset.card_erase_of_mem (Finset.mem_univ _),
        Finset.card_univ, Fintype.card_fin]
    have hs1_ne : s1.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨k, hk_mem⟩ := hs1_ne
    obtain ⟨l, hl_mem, hlk, l2, -, hHl, W2, hW2⟩ :=
      hPoly_partner_step hna α β γ δ hΔ hk_mem hH_not_dvd_L (mul_ne_zero one_ne_zero hl10) hc hW1'
    have hs2_card : (s1.erase k).erase l = ∅ := by
      apply Finset.card_eq_zero.mp
      have hl_mem' : l ∈ s1.erase k := Finset.mem_erase.mpr ⟨hlk, hl_mem⟩
      rw [Finset.card_erase_of_mem hl_mem', Finset.card_erase_of_mem hk_mem, hs1_card]
    rw [hs2_card, Finset.prod_empty, mul_one, one_mul] at hW2
    set pf := fun i : Fin 4 => dPoly (α i) (β i) * dPoly (γ i) (δ i)
    have hL4 : (∏ i : Fin 4, pf i) = (pf 0 * pf j) * (pf k * pf l) := by
      have h1 : (∏ i : Fin 4, pf i) = pf 0 * ∏ i ∈ (Finset.univ : Finset (Fin 4)).erase 0, pf i :=
        (Finset.mul_prod_erase _ _ (Finset.mem_univ 0)).symm
      have h2' : ∏ i ∈ (Finset.univ : Finset (Fin 4)).erase 0, pf i = pf j * ∏ i ∈ s1, pf i :=
        (Finset.mul_prod_erase _ _ hj_mem).symm
      have h3 : ∏ i ∈ s1, pf i = pf k * ∏ i ∈ s1.erase k, pf i :=
        (Finset.mul_prod_erase _ _ hk_mem).symm
      have h4 : ∏ i ∈ s1.erase k, pf i = pf l * ∏ i ∈ (s1.erase k).erase l, pf i :=
        (Finset.mul_prod_erase _ _ (Finset.mem_erase.mpr ⟨hlk, hl_mem⟩)).symm
      rw [h1, h2', h3, h4, hs2_card, Finset.prod_empty, mul_one]
      ring
    change C (l1 * l2) * (∏ i : Fin 4, pf i) = C c * W2 ^ 2 at hW2
    rw [hL4] at hW2
    exact nogo_j1728_two_pairs h2 ha hna hneg1 (hΔ 0) (hΔ j) (hΔ k) (hΔ l) hHj hHl hc hW2

end ElligatorPrimeJ0
