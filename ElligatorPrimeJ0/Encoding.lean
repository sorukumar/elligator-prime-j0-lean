/-
Copyright 2026 Saurabh Kumar.
Licensed under the Apache License, Version 2.0 (http://www.apache.org/licenses/LICENSE-2.0).
-/
module

public import ElligatorPrimeJ0.Defs
public import ElligatorPrimeJ0.FourBranch
import Mathlib.Tactic

/-!
# The Elligator Prime encoding for any non-affine root-permuting Möbius map

Shared engine for Theorems 2 and 3 (ePrint 2026/3058, Lemmas 9 & 12, Theorems 10 & 13). Given a
non-affine Möbius map `ρ = (α, β, γ, η)` with `(γ x + η)^3 g(ρ x) = c g(x)` (`c ≠ 0`) and a
nonsquare `D`, the four branches `X_p(t), X_p(D/t), ρ(X_p(t)), ρ(X_p(D/t))` satisfy the odd-parity
identity, and `epEnc` restricted to the squares is injective with exact decoder `epDec`.
-/

@[expose] public section

namespace ElligatorPrimeJ0

open Polynomial

variable {K : Type*} [Field K]

/-! ### Elementary Möbius algebra -/

theorem epX_sub_w (w D t : K) : epX w D t - w = (t - D) / (t - 1) := by
  unfold epX; ring

/-- `X_p` is inverted by `z ↦ (z - w - D)/(z - w - 1)`. -/
theorem epX_inv {w D t : K} (hD1 : D ≠ 1) (ht1 : t ≠ 1) :
    (epX w D t - w - D) / (epX w D t - w - 1) = t := by
  have h1 : t - 1 ≠ 0 := sub_ne_zero.mpr ht1
  have h2 : 1 - D ≠ 0 := sub_ne_zero.mpr (Ne.symm hD1)
  have e1 : epX w D t - w - D = t * (1 - D) / (t - 1) := by unfold epX; field_simp; ring
  have e2 : epX w D t - w - 1 = (1 - D) / (t - 1) := by unfold epX; field_simp; ring
  rw [e1, e2]; field_simp

/-- The Möbius map is inverted by `v ↦ (η v - β)/(α - γ v)`. -/
theorem mob_inv {α β γ η x : K} (hdet : α * η - β * γ ≠ 0) (hx : γ * x + η ≠ 0) :
    (η * mob α β γ η x - β) / (α - γ * mob α β γ η x) = x := by
  unfold mob
  have e1 : η * ((α * x + β) / (γ * x + η)) - β = x * (α * η - β * γ) / (γ * x + η) := by
    rw [mul_div_assoc', div_sub' hx, div_left_inj' hx]; ring
  have e2 : α - γ * ((α * x + β) / (γ * x + η)) = (α * η - β * γ) / (γ * x + η) := by
    rw [mul_div_assoc', sub_div' hx, div_left_inj' hx]; ring
  rw [e1, e2, div_div_div_cancel_right₀ hx, mul_div_assoc, div_self hdet, mul_one]

/-- Evaluating the polynomial identity `mobCubic = c • g` at a point off the pole. -/
theorem mob_cubic_eval {a b α β γ η c : K} (h : mobCubic a b α β γ η = C c * gpoly a b) (x : K)
    (hx : γ * x + η ≠ 0) : (γ * x + η) ^ 3 * wg a b (mob α β γ η x) = c * wg a b x := by
  have := congrArg (Polynomial.eval x) h
  simp only [mobCubic, gpoly, eval_add, eval_mul, eval_pow, eval_C, eval_X] at this
  unfold wg mob
  rw [← this]
  set u := γ * x + η
  field_simp

/-! ### Squares in a finite field -/

/-- A finite field of odd characteristic has exactly `(q + 1)/2` squares (including `0`). -/
theorem ncard_squares [Fintype K] (hK : ringChar K ≠ 2) :
    {t : K | IsSquare t}.ncard = (Fintype.card K + 1) / 2 := by
  classical
  obtain ⟨D, hD⟩ := FiniteField.exists_nonsquare hK
  have hD0 : D ≠ 0 := by rintro rfl; exact hD ⟨0, by ring⟩
  set S := {t : K | IsSquare t}
  have himg : (fun t => D * t) '' (S \ {0}) = Sᶜ := by
    ext u
    simp only [Set.mem_image, Set.mem_sdiff, Set.mem_singleton_iff, Set.mem_compl_iff, S,
      Set.mem_ofPred_eq]
    constructor
    · rintro ⟨t, ⟨ht, ht0⟩, rfl⟩ hsq
      apply hD
      have := (quadraticChar_one_iff_isSquare ht0).mpr ht
      have h2 : quadraticChar K (D * t) = 1 :=
        (quadraticChar_one_iff_isSquare (mul_ne_zero hD0 ht0)).mpr hsq
      rw [map_mul, this, mul_one] at h2
      exact (quadraticChar_one_iff_isSquare hD0).mp h2
    · intro hu
      have hu0 : u ≠ 0 := by rintro rfl; exact hu ⟨0, by ring⟩
      refine ⟨u / D, ⟨?_, div_ne_zero hu0 hD0⟩, by field_simp⟩
      have h1 := quadraticChar_neg_one_iff_not_isSquare.mpr hu
      have h2 := quadraticChar_neg_one_iff_not_isSquare.mpr hD
      apply (quadraticChar_one_iff_isSquare (div_ne_zero hu0 hD0)).mp
      have h3 := map_mul (quadraticChar K) (u / D) D
      rw [div_mul_cancel₀ u hD0, h1, h2] at h3
      linarith
  have hinj : Set.InjOn (fun t => D * t) (S \ {0}) := fun x _ y _ h =>
    mul_left_cancel₀ hD0 h
  have hcompl : (S \ {0}).ncard = Sᶜ.ncard := by rw [← himg, hinj.ncard_image]
  have h0 : (0 : K) ∈ S := ⟨0, by ring⟩
  have hdiff : (S \ {0}).ncard = S.ncard - 1 := Set.ncard_sdiff_singleton_of_mem h0
  have htot : S.ncard + Sᶜ.ncard = Fintype.card K := by
    rw [Set.ncard_add_ncard_compl, Nat.card_eq_fintype_card]
  have hpos : 1 ≤ S.ncard := by
    rw [Nat.one_le_iff_ne_zero]; intro h
    rw [Set.ncard_eq_zero] at h; rw [h] at h0; exact h0
  omega

/-! ### Odd parity from the Möbius identity -/

/-- If `(γ x + η)^3 g(ρ x) = c g(x)`, the four branches over `x1, x2` multiply to `χ(H1 H2)`, which
is `-1` whenever `H1 H2` is a nonsquare. -/
theorem parity_of_mob [Fintype K] [DecidableEq K] {a b α β γ η c x1 x2 : K} (hc : c ≠ 0)
    (hρ : ∀ x, γ * x + η ≠ 0 → (γ * x + η) ^ 3 * wg a b (mob α β γ η x) = c * wg a b x)
    (hg1 : wg a b x1 ≠ 0) (hg2 : wg a b x2 ≠ 0) (hH1 : γ * x1 + η ≠ 0) (hH2 : γ * x2 + η ≠ 0)
    (hns : ¬ IsSquare ((γ * x1 + η) * (γ * x2 + η))) :
    fourProd a b x1 x2 (mob α β γ η x1) (mob α β γ η x2) = -1 := by
  unfold fourProd
  have e1 := congrArg (quadraticChar K) (hρ x1 hH1)
  have e2 := congrArg (quadraticChar K) (hρ x2 hH2)
  have hH := quadraticChar_neg_one_iff_not_isSquare.mpr hns
  simp only [map_mul, map_pow] at e1 e2 hH
  have s1 := quadraticChar_sq_one hH1
  have s2 := quadraticChar_sq_one hH2
  have sc := quadraticChar_sq_one hc
  have sg1 := quadraticChar_sq_one hg1
  have sg2 := quadraticChar_sq_one hg2
  set h1 := quadraticChar K (γ * x1 + η)
  set h2 := quadraticChar K (γ * x2 + η)
  set χc := quadraticChar K c
  set χ1 := quadraticChar K (wg a b x1)
  set χ2 := quadraticChar K (wg a b x2)
  set χ3 := quadraticChar K (wg a b (mob α β γ η x1))
  set χ4 := quadraticChar K (wg a b (mob α β γ η x2))
  have h3 : χ3 = h1 * χc * χ1 := by linear_combination h1 * e1 - (h1 ^ 2 + 1) * χ3 * s1
  have h4 : χ4 = h2 * χc * χ2 := by linear_combination h2 * e2 - (h2 ^ 2 + 1) * χ4 * s2
  rw [h3, h4]
  linear_combination hH + h1 * h2 * χ1 ^ 2 * χ2 ^ 2 * sc + h1 * h2 * χ2 ^ 2 * sg1 + h1 * h2 * sg2

/-! ### The encoding -/

/-- Points with `y ≠ 0` on `y^2 = g(x)` are nonsingular (odd characteristic). -/
theorem nonsingular_of_y_ne {a b x y : K} (hK : ringChar K ≠ 2) (hy : y ≠ 0)
    (h : y ^ 2 = wg a b x) : (swc a b).Nonsingular x y := by
  rw [WeierstrassCurve.Affine.nonsingular_iff']
  refine ⟨?_, Or.inr ?_⟩
  · rw [WeierstrassCurve.Affine.equation_iff']
    simp only [swc]; unfold wg at h; linear_combination h
  · simp only [swc]
    intro h'
    have h2 : (2 : K) * y = 0 := by linear_combination h'
    rcases mul_eq_zero.mp h2 with h2 | h2
    · exact Ring.two_ne_zero hK h2
    · exact hy h2

/-- A simple root `θ` gives the nonsingular 2-torsion point `(θ, 0)`. -/
theorem nonsingular_two_torsion {a b θ : K} (h : wg a b θ = 0) (hs : 3 * θ ^ 2 + a ≠ 0) :
    (swc a b).Nonsingular θ 0 := by
  rw [WeierstrassCurve.Affine.nonsingular_iff']
  refine ⟨?_, Or.inl ?_⟩
  · rw [WeierstrassCurve.Affine.equation_iff']
    simp only [swc]; unfold wg at h; linear_combination -h
  · simp only [swc]; intro h'; apply hs; linear_combination -h'


/-- Branch data for one parameter `s` (with `s = 0` standing for the orbit `{0, ∞}`). -/
theorem ep_branch_data [DecidableEq K] {γ η D s : K} (hγ : γ ≠ 0) (hD0 : D ≠ 0) (hD1 : D ≠ 1) (hs1 : s ≠ 1)
    (hsD : s ≠ D) :
    γ * (if s = 0 then -η / γ + D else epX (-η / γ) D s) + η ≠ 0 ∧
    γ * (if s = 0 then -η / γ + 1 else epX (-η / γ) D (D / s)) + η ≠ 0 ∧
    (γ * (if s = 0 then -η / γ + D else epX (-η / γ) D s) + η) *
      (γ * (if s = 0 then -η / γ + 1 else epX (-η / γ) D (D / s)) + η) = γ ^ 2 * D ∧
    ((if s = 0 then -η / γ + D else epX (-η / γ) D s) - -η / γ - D) /
      ((if s = 0 then -η / γ + D else epX (-η / γ) D s) - -η / γ - 1) =
        (if s = 0 then 0 else s) ∧
    ((if s = 0 then -η / γ + 1 else epX (-η / γ) D (D / s)) - -η / γ - D) /
      ((if s = 0 then -η / γ + 1 else epX (-η / γ) D (D / s)) - -η / γ - 1) =
        (if s = 0 then 0 else D / s) := by
  have hw : ∀ u : K, γ * (-η / γ + u) + η = γ * u := by intro u; field_simp; ring
  by_cases hs0 : s = 0
  · simp only [hs0, ite_true, hw]
    refine ⟨mul_ne_zero hγ hD0, by simpa using hγ, by ring, ?_, ?_⟩
    · ring_nf
    · ring_nf
  · simp only [hs0, ite_false]
    have h1 : s - 1 ≠ 0 := sub_ne_zero.mpr hs1
    have h2 : s - D ≠ 0 := sub_ne_zero.mpr hsD
    have hDs1 : D / s ≠ 1 := by
      intro h; apply hsD; field_simp at h; exact h.symm
    have hDs2 : D / s - 1 ≠ 0 := sub_ne_zero.mpr hDs1
    have hDsD : D / s - D ≠ 0 := by
      intro h; apply hs1
      have : D * (1 - s) = 0 := by field_simp at h; linear_combination h
      rcases mul_eq_zero.mp this with h | h
      · exact absurd h hD0
      · linear_combination -h
    have hX1 : γ * epX (-η / γ) D s + η = γ * ((s - D) / (s - 1)) := by unfold epX; rw [hw]
    have hX2 : γ * epX (-η / γ) D (D / s) + η = γ * ((D / s - D) / (D / s - 1)) := by
      unfold epX; rw [hw]
    refine ⟨?_, ?_, ?_, epX_inv hD1 hs1, epX_inv hD1 hDs1⟩
    · rw [hX1]; exact mul_ne_zero hγ (div_ne_zero h2 h1)
    · rw [hX2]; exact mul_ne_zero hγ (div_ne_zero hDsD hDs2)
    · rw [hX1, hX2]
      have e1 : D / s - D = D * (1 - s) / s := by field_simp
      have e2 : D / s - 1 = (D - s) / s := by field_simp
      rw [e1, e2]
      have h3 : D - s ≠ 0 := sub_ne_zero.mpr (Ne.symm hsD)
      field_simp
      ring

/-- `D / s` is a nonsquare when `D` is a nonsquare and `s` a nonzero square. -/
theorem not_isSquare_div {D s : K} (hD : ¬ IsSquare D) (hs : IsSquare s) (hs0 : s ≠ 0) :
    ¬ IsSquare (D / s) := by
  intro h; apply hD
  have : D = D / s * s := by field_simp
  rw [this]; exact h.mul hs

/-- The orbit representative chosen by the decoder is always a square. -/
theorem rep_isSquare [Fintype K] [DecidableEq K] {D t : K} (hD : ¬ IsSquare D) [Decidable (IsSquare t)] :
    IsSquare (if IsSquare t then t else D / t) := by
  by_cases h : IsSquare t
  · rw [ite_eq_left h]; exact h
  · rw [ite_eq_right h]
    have ht0 : t ≠ 0 := by rintro rfl; exact h ⟨0, by ring⟩
    have hD0 : D ≠ 0 := by rintro rfl; exact hD ⟨0, by ring⟩
    have h1 := quadraticChar_neg_one_iff_not_isSquare.mpr h
    have h2 := quadraticChar_neg_one_iff_not_isSquare.mpr hD
    apply (quadraticChar_one_iff_isSquare (div_ne_zero hD0 ht0)).mp
    have h3 := map_mul (quadraticChar K) (D / t) t
    rw [div_mul_cancel₀ D ht0, h1, h2] at h3
    linarith

open Classical in
/-- Unfolding the decoder on an affine point. -/
theorem epDec_some_eq [Fintype K] [DecidableEq K] {a b α β γ η D : K} {sgn : K → Bool}
    (P : K × K) (s z0 : K)
    (hz : (if P.2 ≠ 0 ∧ sgn P.2 = true then (η * P.1 - β) / (α - γ * P.1) else P.1) = z0)
    (hrep : (if IsSquare ((z0 - -η / γ - D) / (z0 - -η / γ - 1)) then
      (z0 - -η / γ - D) / (z0 - -η / γ - 1) else D / ((z0 - -η / γ - D) / (z0 - -η / γ - 1))) = s)
    (henc : epEnc a b α β γ η D sgn s = some P) : epDec a b α β γ η D sgn (some P) = some s := by
  unfold epDec
  dsimp only
  rw [hz, hrep, ite_eq_left henc]

open Classical in
theorem epDec_some_spec [Fintype K] [DecidableEq K] {a b α β γ η D : K} {sgn : K → Bool}
    (hD : ¬ IsSquare D) (P : K × K) (t : K) (h : epDec a b α β γ η D sgn (some P) = some t) :
    IsSquare t ∧ epEnc a b α β γ η D sgn t = some P := by
  unfold epDec at h
  dsimp only at h
  obtain ⟨h1, rfl⟩ := ite_some_none_eq_some h
  exact ⟨rep_isSquare hD, h1⟩


theorem rep_fst [DecidableEq K] {D s : K} (hs : IsSquare s)
    {_ : Decidable (IsSquare (if s = 0 then (0 : K) else s))} :
    (if IsSquare (if s = 0 then (0 : K) else s) then (if s = 0 then (0 : K) else s)
      else D / (if s = 0 then (0 : K) else s)) = s := by
  have hu : IsSquare (if s = 0 then (0 : K) else s) := by
    split_ifs
    · exact ⟨0, by ring⟩
    · exact hs
  rw [ite_eq_left hu]
  split_ifs with h0
  · exact h0.symm
  · rfl

theorem rep_snd [DecidableEq K] {D s : K} (hD : ¬ IsSquare D) (hs : IsSquare s)
    {_ : Decidable (IsSquare (if s = 0 then (0 : K) else D / s))} :
    (if IsSquare (if s = 0 then (0 : K) else D / s) then (if s = 0 then (0 : K) else D / s)
      else D / (if s = 0 then (0 : K) else D / s)) = s := by
  have hD0 : D ≠ 0 := by rintro rfl; exact hD ⟨0, by ring⟩
  by_cases h0 : s = 0
  · have hu : IsSquare (if s = 0 then (0 : K) else D / s) := by
      rw [ite_eq_left h0]; exact ⟨0, by ring⟩
    rw [ite_eq_left hu, ite_eq_left h0, h0]
  · have hu : ¬ IsSquare (if s = 0 then (0 : K) else D / s) := by
      rw [ite_eq_right h0]; exact not_isSquare_div hD hs h0
    rw [ite_eq_right hu, ite_eq_right h0, div_div_cancel₀ hD0]

/-- **Shared engine for Theorems 2 and 3.** -/
theorem ep_encoding [Fintype K] [DecidableEq K] (hK : ringChar K ≠ 2) {a b α β γ η c D : K}
    (hγ : γ ≠ 0) (hdet : α * η - β * γ ≠ 0) (hc : c ≠ 0)
    (hρ : ∀ x, γ * x + η ≠ 0 → (γ * x + η) ^ 3 * wg a b (mob α β γ η x) = c * wg a b x)
    (hD : ¬ IsSquare D) (hsimple : ∀ θ, wg a b θ = 0 → 3 * θ ^ 2 + a ≠ 0)
    (sgn : K → Bool) (hsgn : ∀ y : K, y ≠ 0 → sgn (-y) = !sgn y) :
    (∀ t x y, IsSquare t → epEnc a b α β γ η D sgn t = some (x, y) →
        (swc a b).Nonsingular x y ∧ (y = 0 → wg a b x = 0)) ∧
    IsInvEncoding {t | IsSquare t} (epPt a b α β γ η D sgn) (epDecPt a b α β γ η D sgn) ∧
    (epPt a b α β γ η D sgn '' {t | IsSquare t}).ncard = (Fintype.card K + 1) / 2 := by
  have hD0 : D ≠ 0 := by rintro rfl; exact hD ⟨0, by ring⟩
  have hD1 : D ≠ 1 := by rintro rfl; exact hD ⟨1, by ring⟩
  have hg_r : ∀ x, γ * x + η ≠ 0 → wg a b x ≠ 0 → wg a b (mob α β γ η x) ≠ 0 := by
    intro x hx hgx h0
    have := hρ x hx
    rw [h0, mul_zero] at this
    exact mul_ne_zero hc hgx this.symm
  have hnsq : ¬ IsSquare (γ ^ 2 * D) := by
    rintro ⟨r, hr⟩; apply hD; refine ⟨r / γ, ?_⟩; field_simp; linear_combination hr
  have main : ∀ s, IsSquare s → s ≠ 1 → ∃ P : K × K, epEnc a b α β γ η D sgn s = some P ∧
      (swc a b).Nonsingular P.1 P.2 ∧ (P.2 = 0 → wg a b P.1 = 0) ∧
      epDec a b α β γ η D sgn (some P) = some s := by
    intro s hs hs1
    have hsD : s ≠ D := by rintro rfl; exact hD hs
    obtain ⟨hH1, hH2, hprod, hinv1, hinv2⟩ := ep_branch_data (η := η) hγ hD0 hD1 hs1 hsD
    set x1 := (if s = 0 then -η / γ + D else epX (-η / γ) D s) with hx1
    set x2 := (if s = 0 then -η / γ + 1 else epX (-η / γ) D (D / s)) with hx2
    have henc : epEnc a b α β γ η D sgn s = if wg a b x1 = 0 then some (x1, 0) else
        if wg a b x2 = 0 then some (x2, 0) else
          some (fbSel a b sgn x1 x2 (mob α β γ η x1) (mob α β γ η x2)) := by
      unfold epEnc; dsimp only; rw [ite_eq_right hs1]
    by_cases hg1 : wg a b x1 = 0
    · have he : epEnc a b α β γ η D sgn s = some (x1, 0) := by rw [henc, ite_eq_left hg1]
      refine ⟨(x1, 0), he, nonsingular_two_torsion hg1 (hsimple _ hg1), fun _ => hg1, ?_⟩
      refine epDec_some_eq (x1, 0) s x1 ?_ ?_ he
      · rw [ite_eq_right (by simp)]
      · rw [hinv1]; exact rep_fst hs
    by_cases hg2 : wg a b x2 = 0
    · have he : epEnc a b α β γ η D sgn s = some (x2, 0) := by
        rw [henc, ite_eq_right hg1, ite_eq_left hg2]
      refine ⟨(x2, 0), he, nonsingular_two_torsion hg2 (hsimple _ hg2), fun _ => hg2, ?_⟩
      refine epDec_some_eq (x2, 0) s x2 ?_ ?_ he
      · rw [ite_eq_right (by simp)]
      · rw [hinv2]; exact rep_snd hD hs
    have hpar : fourProd a b x1 x2 (mob α β γ η x1) (mob α β γ η x2) = -1 :=
      parity_of_mob hc hρ hg1 hg2 hH1 hH2 (by rw [hprod]; exact hnsq)
    obtain ⟨e1, e2, -, e4⟩ :=
      fbSel_spec a b sgn hsgn hg1 hg2 (hg_r _ hH1 hg1) (hg_r _ hH2 hg2) hpar
    set P := fbSel a b sgn x1 x2 (mob α β γ η x1) (mob α β γ η x2) with hP
    have he : epEnc a b α β γ η D sgn s = some P := by
      rw [henc, ite_eq_right hg1, ite_eq_right hg2]
    refine ⟨P, he, nonsingular_of_y_ne hK e2 e1, fun h => absurd h e2, ?_⟩
    rcases e4 with ⟨hsg, hx | hx⟩ | ⟨hsg, hx | hx⟩
    · refine epDec_some_eq P s x1 ?_ ?_ he
      · rw [ite_eq_right (by simp [hsg]), hx]
      · rw [hinv1]; exact rep_fst hs
    · refine epDec_some_eq P s x2 ?_ ?_ he
      · rw [ite_eq_right (by simp [hsg]), hx]
      · rw [hinv2]; exact rep_snd hD hs
    · refine epDec_some_eq P s x1 ?_ ?_ he
      · rw [ite_eq_left ⟨e2, hsg⟩, hx, mob_inv hdet hH1]
      · rw [hinv1]; exact rep_fst hs
    · refine epDec_some_eq P s x2 ?_ ?_ he
      · rw [ite_eq_left ⟨e2, hsg⟩, hx, mob_inv hdet hH2]
      · rw [hinv2]; exact rep_snd hD hs
  have enc1 : epEnc a b α β γ η D sgn 1 = none := by
    unfold epEnc; dsimp only; rw [ite_eq_left rfl]
  have decEnc : ∀ s, IsSquare s →
      epDecPt a b α β γ η D sgn (epPt a b α β γ η D sgn s) = some s := by
    intro s hs
    by_cases hs1 : s = 1
    · subst hs1
      simp only [epDecPt, epPt, enc1, toPoint]
      rfl
    · obtain ⟨P, he, hns, -, hd⟩ := main s hs hs1
      simp only [epDecPt, epPt, he, toPoint, hns, dite_true, ofPoint]
      exact hd
  have rej : ∀ P t, epDecPt a b α β γ η D sgn P = some t →
      t ∈ {t : K | IsSquare t} ∧ epPt a b α β γ η D sgn t = P := by
    intro P t h
    cases P with
    | zero =>
      simp only [epDecPt, ofPoint, epDec, Option.some.injEq] at h
      subst h
      refine ⟨⟨1, by ring⟩, ?_⟩
      simp only [epPt, enc1, toPoint]
      rfl
    | some x y hxy =>
      simp only [epDecPt, ofPoint] at h
      obtain ⟨hsq, he⟩ := epDec_some_spec hD (x, y) t h
      refine ⟨hsq, ?_⟩
      simp only [epPt, he, toPoint, hxy, dite_true]
  have inj : Set.InjOn (epPt a b α β γ η D sgn) {t | IsSquare t} := by
    intro s hs s' hs' h
    have h1 := decEnc s hs
    rw [h, decEnc s' hs'] at h1
    exact (Option.some.inj h1).symm
  refine ⟨?_, ⟨inj, decEnc, rej⟩, by rw [inj.ncard_image, ncard_squares hK]⟩
  intro t x y ht he
  by_cases ht1 : t = 1
  · subst ht1; rw [enc1] at he; exact absurd he (by simp)
  · obtain ⟨P, he', hns, h0, -⟩ := main t ht ht1
    rw [he] at he'
    cases he'
    exact ⟨hns, h0⟩

end ElligatorPrimeJ0
