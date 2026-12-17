/-
Copyright 2026 Saurabh Kumar.
Licensed under the Apache License, Version 2.0 (http://www.apache.org/licenses/LICENSE-2.0).
-/
module

public import ElligatorPrimeJ0.Defs
public import ElligatorPrimeJ0.Encoding
public import ElligatorPrimeJ0.CaseTwo
import Mathlib.Tactic

/-!
# Case I: irreducible cubic (Theorem 2)

Formalizes ePrint 2026/3058, Lemma 8, Lemma 9 and Theorem 10. In `L = K[X]/⟨g⟩` with
`θ = root g`, the Frobenius `x ↦ x^q` is a `K`-algebra endomorphism. Writing
`θ^q = h₂ θ² + h₁ θ + h₀` gives an explicit solution `(α, β, γ, η)` of `α θ + β = θ^q (γ θ + η)`;
every solution with `γ = 0` vanishes (this uses `a ≠ 0` and `θ^q ≠ θ`), which yields `γ ≠ 0`,
uniqueness up to scaling, `α η - β γ ≠ 0`, and `(γ x + η)^3 g(ρ x) = c g(x)`.
-/

@[expose] public section

namespace ElligatorPrimeJ0

open Polynomial

variable {K : Type*} [Field K]

theorem gpoly_natDegree (a b : K) : (gpoly a b).natDegree = 3 := by
  unfold gpoly; compute_degree!

theorem gpoly_monic (a b : K) : (gpoly a b).Monic := by
  unfold gpoly; monicity!

theorem gpoly_eval (a b x : K) : (gpoly a b).eval x = wg a b x := by
  simp [gpoly, wg]

theorem gpoly_aeval {A : Type*} [CommRing A] [Algebra K A] (a b : K) (x : A) :
    aeval x (gpoly a b) = x ^ 3 + algebraMap K A a * x + algebraMap K A b := by
  simp [gpoly, aeval_C]

theorem quad_repr {r : K[X]} (h : r.natDegree < 3) :
    r = C (r.coeff 2) * X ^ 2 + C (r.coeff 1) * X + C (r.coeff 0) := by
  conv_lhs => rw [as_sum_range' r 3 h]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, ← C_mul_X_pow_eq_monomial]; ring

/-- An irreducible cubic has no roots. -/
theorem wg_ne_zero_of_irreducible {a b : K} (hirr : Irreducible (gpoly a b)) (x : K) :
    wg a b x ≠ 0 := by
  have := hirr.not_isRoot_of_natDegree_ne_one (by rw [gpoly_natDegree]; norm_num) (x := x)
  rwa [IsRoot.def, gpoly_eval] at this

section Frobenius

variable [Fintype K] {a b : K}

local notation "L" => AdjoinRoot (gpoly a b)
local notation "ι" => algebraMap K (AdjoinRoot (gpoly a b))
local notation "θ" => AdjoinRoot.root (gpoly a b)

omit [Fintype K] in
/-- `1, θ, θ²` are linearly independent over `K`. -/
theorem quad_zero {e2 e1 e0 : K} (h : ι e2 * θ ^ 2 + ι e1 * θ + ι e0 = 0) :
    e2 = 0 ∧ e1 = 0 ∧ e0 = 0 := by
  have hp : AdjoinRoot.mk (gpoly a b) (C e2 * X ^ 2 + C e1 * X + C e0) = 0 := by
    rw [← AdjoinRoot.aeval_eq]; simpa [AdjoinRoot.algebraMap_eq] using h
  rw [AdjoinRoot.mk_eq_zero] at hp
  have h0 : C e2 * X ^ 2 + C e1 * X + C e0 = 0 := by
    apply eq_zero_of_dvd_of_natDegree_lt hp
    rw [gpoly_natDegree]
    have : (C e2 * X ^ 2 + C e1 * X + C e0 : K[X]).natDegree ≤ 2 := by compute_degree
    omega
  have c0 := congrArg (coeff · 0) h0
  have c1 := congrArg (coeff · 1) h0
  have c2 := congrArg (coeff · 2) h0
  simp at c0 c1 c2
  exact ⟨c2, c1, c0⟩

omit [Fintype K] in
theorem root_eq : θ ^ 3 + ι a * θ + ι b = 0 := by
  rw [← gpoly_aeval, AdjoinRoot.aeval_eq, AdjoinRoot.mk_self]

/-- Frobenius preserves the roots of `g`. -/
theorem root_frob_pow (n : ℕ) :
    (θ ^ (Fintype.card K) ^ n) ^ 3 + ι a * θ ^ (Fintype.card K) ^ n + ι b = 0 := by
  induction n with
  | zero => simpa using root_eq
  | succ n ih =>
    have := congrArg (FiniteField.frobeniusAlgHom K L) ih
    simp only [map_add, map_mul, map_pow, AlgHom.commutes, map_zero,
      FiniteField.coe_frobeniusAlgHom] at this
    rw [← this]; ring

/-- `θ` is not in `K`: `θ^q ≠ θ`. -/
theorem frob_ne (hirr : Irreducible (gpoly a b)) : θ ^ Fintype.card K ≠ θ := by
  classical
  have := Fact.mk hirr
  intro h
  set p : K[X] := X ^ Fintype.card K - X
  have hmon : p.Monic := monic_X_pow_sub (by
    rw [degree_X]; exact_mod_cast Fintype.one_lt_card)
  have hroots : Multiset.card p.roots = p.natDegree := by
    rw [FiniteField.roots_X_pow_card_sub_X, FiniteField.X_pow_card_sub_X_natDegree_eq K
      Fintype.one_lt_card]
    rfl
  have hprod := prod_multiset_X_sub_C_of_monic_of_roots_card_eq hmon hroots
  have h0 : aeval θ p = 0 := by simp [p, h]
  rw [← hprod, FiniteField.roots_X_pow_card_sub_X] at h0
  simp only [map_multiset_prod, Multiset.map_map, Function.comp_def, map_sub, aeval_X,
    aeval_C] at h0
  obtain ⟨z, -, hz0⟩ := Multiset.mem_map.mp (Multiset.prod_eq_zero_iff.mp h0)
  have hθ : θ = ι z := sub_eq_zero.mp hz0
  have := root_eq (a := a) (b := b)
  rw [hθ] at this
  have h2 : ι (wg a b z) = 0 := by unfold wg; simpa using this
  rw [map_eq_zero_iff _ (algebraMap K L).injective] at h2
  exact wg_ne_zero_of_irreducible hirr z h2

/-- A solution with `γ = 0` vanishes. -/
theorem sol_gamma_zero (hK : 3 < ringChar K) (ha : a ≠ 0) (hirr : Irreducible (gpoly a b))
    {α β η : K} (h : ι α * θ + ι β = θ ^ Fintype.card K * (ι 0 * θ + ι η)) :
    α = 0 ∧ β = 0 ∧ η = 0 := by
  have := Fact.mk hirr
  obtain ⟨-, h2, h3⟩ := char_gt_three_facts hK
  have hb : b ≠ 0 := by
    have := wg_ne_zero_of_irreducible hirr 0; unfold wg at this; simpa using this
  by_cases hη : η = 0
  · subst hη
    simp only [map_zero, zero_mul, zero_add, mul_zero] at h
    have := quad_zero (a := a) (b := b) (e2 := 0) (e1 := α) (e0 := β) (by simpa using h)
    exact ⟨this.2.1, this.2.2, rfl⟩
  · exfalso
    set u := α / η; set v := β / η
    have hq : θ ^ Fintype.card K = ι u * θ + ι v := by
      have hη' : ι η ≠ 0 := by rwa [ne_eq, map_eq_zero_iff _ (algebraMap K L).injective]
      simp only [map_zero, zero_mul, zero_add] at h
      simp only [u, v, map_div₀]
      field_simp
      linear_combination -h
    have hr := root_frob_pow (a := a) (b := b) 1
    rw [pow_one, hq] at hr
    -- `g(u θ + v) - u^3 g(θ)` is a quadratic in `θ` that vanishes
    have hq0 := root_eq (a := a) (b := b)
    have hz := quad_zero (a := a) (b := b) (e2 := 3 * u ^ 2 * v)
      (e1 := 3 * u * v ^ 2 + a * u - a * u ^ 3) (e0 := v ^ 3 + a * v + b - u ^ 3 * b) (by
        simp only [map_add, map_mul, map_sub, map_pow, map_ofNat]
        linear_combination hr - (ι u) ^ 3 * hq0)
    obtain ⟨e2, e1, e0⟩ := hz
    by_cases hu : u = 0
    · apply wg_ne_zero_of_irreducible hirr v; unfold wg; rw [hu] at e0; linear_combination e0
    · have hv : v = 0 := by
        have : (3 * u ^ 2) * v = 0 := by linear_combination e2
        exact (mul_eq_zero.mp this).resolve_left (mul_ne_zero h3 (pow_ne_zero 2 hu))
      have hu2 : u ^ 2 = 1 := by
        rw [hv] at e1
        have : (a * u) * (1 - u ^ 2) = 0 := by linear_combination e1
        have := (mul_eq_zero.mp this).resolve_left (mul_ne_zero ha hu)
        linear_combination -this
      have hu3 : u ^ 3 = 1 := by
        rw [hv] at e0
        have : b * (1 - u ^ 3) = 0 := by linear_combination e0
        have := (mul_eq_zero.mp this).resolve_left hb
        linear_combination -this
      have hu1 : u = 1 := by
        have : u * u ^ 2 = u ^ 3 := by ring
        rw [hu2, hu3, mul_one] at this; exact this
      apply frob_ne hirr
      rw [hq, hu1, hv]; simp

/-- Solutions of `α θ + β = θ^q (γ θ + η)` form a `K`-subspace. -/
theorem sol_sub {α β γ η α' β' γ' η' κ : K}
    (h : ι α * θ + ι β = θ ^ Fintype.card K * (ι γ * θ + ι η))
    (h' : ι α' * θ + ι β' = θ ^ Fintype.card K * (ι γ' * θ + ι η')) :
    ι (α' - κ * α) * θ + ι (β' - κ * β) =
      θ ^ Fintype.card K * (ι (γ' - κ * γ) * θ + ι (η' - κ * η)) := by
  simp only [map_sub, map_mul]
  linear_combination h' - ι κ * h

theorem frob_mobius (hK : 3 < ringChar K) (ha : a ≠ 0) (hirr : Irreducible (gpoly a b)) :
    ∃ α β γ η : K, γ ≠ 0 ∧ α * η - β * γ ≠ 0 ∧ (∃ c : K, c ≠ 0 ∧
      mobCubic a b α β γ η = C c * gpoly a b) ∧
      let q := Fintype.card K
      let ρ := fun u v : L => ι α * u + ι β = v * (ι γ * u + ι η)
      θ ^ q ≠ θ ∧ ρ θ (θ ^ q) ∧ ρ (θ ^ q) (θ ^ (q ^ 2)) ∧ ρ (θ ^ (q ^ 2)) θ ∧
      ∀ α' β' γ' η' : K, ι α' * θ + ι β' = θ ^ q * (ι γ' * θ + ι η') →
        ∃ κ : K, α' = κ * α ∧ β' = κ * β ∧ γ' = κ * γ ∧ η' = κ * η := by
  have := Fact.mk hirr
  set q := Fintype.card K
  -- coordinates of `θ^q`
  have hg1 : gpoly a b ≠ 1 := by
    intro h; have := gpoly_natDegree a b; rw [h, natDegree_one] at this; norm_num at this
  obtain ⟨r, hr_def⟩ : ∃ r, r = X ^ q %ₘ gpoly a b := ⟨_, rfl⟩
  have hrdeg : r.natDegree < 3 := by
    rw [hr_def, ← gpoly_natDegree a b]; exact natDegree_modByMonic_lt _ (gpoly_monic a b) hg1
  have hr := quad_repr hrdeg
  obtain ⟨h0, hh0⟩ : ∃ h, h = r.coeff 0 := ⟨_, rfl⟩
  obtain ⟨h1, hh1⟩ : ∃ h, h = r.coeff 1 := ⟨_, rfl⟩
  obtain ⟨h2, hh2⟩ : ∃ h, h = r.coeff 2 := ⟨_, rfl⟩
  rw [← hh0, ← hh1, ← hh2] at hr
  have hθq : θ ^ q = ι h2 * θ ^ 2 + ι h1 * θ + ι h0 := by
    have e1 : AdjoinRoot.mk (gpoly a b) (X ^ q) = AdjoinRoot.mk (gpoly a b) r := by
      rw [AdjoinRoot.mk_eq_mk]
      refine ⟨X ^ q /ₘ gpoly a b, ?_⟩
      rw [hr_def]; linear_combination (modByMonic_add_div (X ^ q) (gpoly a b)).symm
    rw [← AdjoinRoot.aeval_eq, ← AdjoinRoot.aeval_eq, hr] at e1
    simpa using e1
  set α := h2 * (h0 - a * h2) - h1 ^ 2
  set β := -b * h2 ^ 2 - h1 * h0
  set γ := h2
  set η := -h1
  have hq0 := root_eq (a := a) (b := b)
  have hsol : ι α * θ + ι β = θ ^ q * (ι γ * θ + ι η) := by
    rw [hθq]; simp only [α, β, γ, η, map_sub, map_mul, map_neg, map_pow]
    linear_combination (-(ι h2) ^ 2) * hq0
  have hne := frob_ne hirr
  -- `γ ≠ 0`
  have hγ : γ ≠ 0 := by
    intro hγ0
    have hs : ι α * θ + ι β = θ ^ q * (ι 0 * θ + ι η) := by rw [← hγ0]; exact hsol
    obtain ⟨-, -, hη0⟩ := sol_gamma_zero hK ha hirr hs
    have hh1' : h1 = 0 := by simpa [η] using hη0
    have : θ ^ q = ι h0 := by rw [hθq, hγ0, hh1']; simp
    have hr1 := root_frob_pow (a := a) (b := b) 1
    rw [pow_one, this] at hr1
    have h2' : ι (wg a b h0) = 0 := by unfold wg; simpa using hr1
    rw [map_eq_zero_iff _ (algebraMap K L).injective] at h2'
    exact wg_ne_zero_of_irreducible hirr _ h2'
  -- uniqueness up to scaling
  have huniq : ∀ α' β' γ' η' : K, ι α' * θ + ι β' = θ ^ q * (ι γ' * θ + ι η') →
      ∃ κ : K, α' = κ * α ∧ β' = κ * β ∧ γ' = κ * γ ∧ η' = κ * η := by
    intro α' β' γ' η' h'
    refine ⟨γ' / γ, ?_⟩
    have hs := sol_sub (κ := γ' / γ) hsol h'
    have hz : γ' - γ' / γ * γ = 0 := by field_simp; ring
    rw [hz] at hs
    obtain ⟨e1, e2, e3⟩ := sol_gamma_zero hK ha hirr hs
    refine ⟨by linear_combination e1, by linear_combination e2, by field_simp, ?_⟩
    linear_combination e3
  -- `γ θ + η ≠ 0`
  have hden : ι γ * θ + ι η ≠ 0 := by
    intro h
    have := quad_zero (a := a) (b := b) (e2 := 0) (e1 := γ) (e0 := η) (by simpa using h)
    exact hγ this.2.1
  -- determinant
  have hdet : α * η - β * γ ≠ 0 := by
    intro hd
    set l := α / γ
    have hβ : β = l * η := by simp only [l]; field_simp; linear_combination -hd
    have hα : α = l * γ := by simp only [l]; field_simp
    have : θ ^ q = ι l := by
      have h' := hsol
      rw [hα, hβ, map_mul, map_mul] at h'
      have : (θ ^ q - ι l) * (ι γ * θ + ι η) = 0 := by linear_combination -h'
      exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_right hden)
    have hr1 := root_frob_pow (a := a) (b := b) 1
    rw [pow_one, this] at hr1
    have h2' : ι (wg a b l) = 0 := by unfold wg; simpa using hr1
    rw [map_eq_zero_iff _ (algebraMap K L).injective] at h2'
    exact wg_ne_zero_of_irreducible hirr _ h2'
  -- the cubic identity
  set c := α ^ 3 + a * α * γ ^ 2 + b * γ ^ 3
  have hc : c ≠ 0 := by
    have := wg_ne_zero_of_irreducible hirr (α / γ)
    intro h0; apply this; unfold wg
    have : c / γ ^ 3 = 0 := by rw [h0, zero_div]
    rw [← this]; field_simp; ring
  have hcub : mobCubic a b α β γ η = C c * gpoly a b := by
    have hfr := root_frob_pow (a := a) (b := b) 1
    rw [pow_one] at hfr
    have hz := quad_zero (a := a) (b := b)
      (e2 := 3 * α ^ 2 * β + a * (β * γ ^ 2 + 2 * α * γ * η) + 3 * b * γ ^ 2 * η)
      (e1 := 3 * α * β ^ 2 + a * (α * η ^ 2 + 2 * β * γ * η) + 3 * b * γ * η ^ 2 - c * a)
      (e0 := β ^ 3 + a * β * η ^ 2 + b * η ^ 3 - c * b) (by
        simp only [c, map_add, map_mul, map_sub, map_pow, map_ofNat]
        have hcι : ι c = ι α ^ 3 + ι a * ι α * ι γ ^ 2 + ι b * ι γ ^ 3 := by
          simp only [c, map_add, map_mul, map_pow]
        linear_combination (ι γ * θ + ι η) ^ 3 * hfr - ι c * hq0 +
          (θ ^ 3 + ι a * θ + ι b) * hcι +
          ((ι α * θ + ι β) ^ 2 + (ι α * θ + ι β) * (θ ^ q * (ι γ * θ + ι η)) +
            (θ ^ q * (ι γ * θ + ι η)) ^ 2 + ι a * (ι γ * θ + ι η) ^ 2) * hsol)
    obtain ⟨e2, e1, e0⟩ := hz
    have : mobCubic a b α β γ η - C c * gpoly a b =
        C (3 * α ^ 2 * β + a * (β * γ ^ 2 + 2 * α * γ * η) + 3 * b * γ ^ 2 * η) * X ^ 2 +
        C (3 * α * β ^ 2 + a * (α * η ^ 2 + 2 * β * γ * η) + 3 * b * γ * η ^ 2 - c * a) * X +
        C (β ^ 3 + a * β * η ^ 2 + b * η ^ 3 - c * b) := by
      simp only [mobCubic, gpoly, c, map_add, map_mul, map_sub, map_pow, map_ofNat]; ring
    rw [e2, e1, e0] at this
    simpa [sub_eq_zero] using this
  -- Frobenius images
  have hfrob : ∀ u v : L, ι α * u + ι β = v * (ι γ * u + ι η) →
      ι α * u ^ q + ι β = v ^ q * (ι γ * u ^ q + ι η) := by
    intro u v h
    have := congrArg (FiniteField.frobeniusAlgHom K L) h
    simpa only [map_add, map_mul, AlgHom.commutes, FiniteField.coe_frobeniusAlgHom] using this
  have hcard : θ ^ q ^ 3 = θ := by
    let : Fintype L := Module.fintypeOfFintype (AdjoinRoot.powerBasis (gpoly_monic a b).ne_zero).basis
    have hc : Fintype.card L = q ^ 3 := by
      rw [Module.card_fintype (AdjoinRoot.powerBasis (gpoly_monic a b).ne_zero).basis,
        Fintype.card_fin, AdjoinRoot.powerBasis_dim, gpoly_natDegree]
    rw [← hc]; exact FiniteField.pow_card θ
  have s1 := hfrob _ _ hsol
  have s2 := hfrob _ _ s1
  have e2 : (θ ^ q) ^ q = θ ^ q ^ 2 := by rw [← pow_mul, sq]
  have e3 : (θ ^ q ^ 2) ^ q = θ := by rw [← pow_mul, show q ^ 2 * q = q ^ 3 by ring, hcard]
  rw [e2] at s1 s2; rw [e3] at s2
  exact ⟨α, β, γ, η, hγ, hdet, ⟨c, hc, hcub⟩, hne, hsol, s1, s2, huniq⟩

end Frobenius

/-- **Theorem 2** (ePrint 2026/3058, Lemmas 8–9, Thm 10). -/
theorem case1_proof [Fintype K] [DecidableEq K] (hK : 3 < ringChar K)
    {a b : K} (ha : a ≠ 0) (hirr : Irreducible (gpoly a b)) :
    (∃ α β γ η : K, γ ≠ 0 ∧ α * η - β * γ ≠ 0 ∧ (∃ c : K, c ≠ 0 ∧
      mobCubic a b α β γ η = C c * gpoly a b) ∧
      let θ := AdjoinRoot.root (gpoly a b); let q := Fintype.card K
      let ρ := fun u v : AdjoinRoot (gpoly a b) => algebraMap K _ α * u + algebraMap K _ β =
        v * (algebraMap K _ γ * u + algebraMap K _ η)
      θ ^ q ≠ θ ∧ ρ θ (θ ^ q) ∧ ρ (θ ^ q) (θ ^ (q ^ 2)) ∧ ρ (θ ^ (q ^ 2)) θ ∧
      ∀ α' β' γ' η' : K, algebraMap K _ α' * θ + algebraMap K _ β' =
          θ ^ q * (algebraMap K _ γ' * θ + algebraMap K _ η') →
        ∃ κ : K, α' = κ * α ∧ β' = κ * β ∧ γ' = κ * γ ∧ η' = κ * η) ∧
    ∀ α β γ η c : K, γ ≠ 0 → α * η - β * γ ≠ 0 → mobCubic a b α β γ η = C c * gpoly a b →
    ∀ D : K, ¬ IsSquare D → ∀ sgn : K → Bool, (∀ y : K, y ≠ 0 → sgn (-y) = !sgn y) →
      let w := -η / γ
      (∀ t : K, t ≠ 0 → t ≠ 1 → t ≠ D → fourProd a b (epX w D t) (epX w D (D / t))
        (mob α β γ η (epX w D t)) (mob α β γ η (epX w D (D / t))) = -1) ∧
      fourProd a b (w + D) (w + 1) (mob α β γ η (w + D)) (mob α β γ η (w + 1)) = -1 ∧
      (∀ t x y, IsSquare t → epEnc a b α β γ η D sgn t = some (x, y) →
        y ≠ 0 ∧ (swc a b).Nonsingular x y) ∧
      IsInvEncoding {t | IsSquare t} (epPt a b α β γ η D sgn) (epDecPt a b α β γ η D sgn) ∧
      (epPt a b α β γ η D sgn '' {t | IsSquare t}).ncard = (Fintype.card K + 1) / 2 := by
  refine ⟨frob_mobius hK ha hirr, ?_⟩
  intro α β γ η c hγ hdet hcub D hD sgn hsgn w
  obtain ⟨hK2, -, -⟩ := char_gt_three_facts hK
  have hρ := mob_cubic_eval hcub
  have hroot := wg_ne_zero_of_irreducible hirr
  have hc : c ≠ 0 := by
    rintro rfl
    have h1 : γ * ((1 - η) / γ) + η = 1 := by field_simp; ring
    have := hρ ((1 - η) / γ) (by rw [h1]; exact one_ne_zero)
    rw [h1, one_pow, one_mul, zero_mul] at this
    exact hroot _ this
  have hD0 : D ≠ 0 := by rintro rfl; exact hD ⟨0, by ring⟩
  have hD1 : D ≠ 1 := by rintro rfl; exact hD ⟨1, by ring⟩
  have hnsq : ¬ IsSquare (γ ^ 2 * D) := by
    rintro ⟨q, hq⟩; apply hD; refine ⟨q / γ, ?_⟩; field_simp; linear_combination hq
  obtain ⟨hns, henc, hcard⟩ := ep_encoding hK2 hγ hdet hc hρ hD
    (fun θ hθ => absurd hθ (hroot θ)) sgn hsgn
  refine ⟨?_, ?_, fun t x y ht he => ?_, henc, hcard⟩
  · intro t ht0 ht1 htD
    obtain ⟨hH1, hH2, hprod, -, -⟩ := ep_branch_data (η := η) hγ hD0 hD1 ht1 htD
    simp only [ht0, ite_false] at hH1 hH2 hprod
    exact parity_of_mob hc hρ (hroot _) (hroot _) hH1 hH2 (by rw [hprod]; exact hnsq)
  · obtain ⟨hH1, hH2, hprod, -, -⟩ := ep_branch_data (η := η) (s := 0) hγ hD0 hD1 zero_ne_one
      (Ne.symm hD0)
    simp only [ite_true] at hH1 hH2 hprod
    exact parity_of_mob hc hρ (hroot _) (hroot _) hH1 hH2 (by rw [hprod]; exact hnsq)
  · obtain ⟨h1, h2⟩ := hns t x y ht he
    exact ⟨fun hy => hroot x (h2 hy), h1⟩

end ElligatorPrimeJ0
