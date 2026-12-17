/-
Copyright 2026 Saurabh Kumar.
Licensed under the Apache License, Version 2.0 (http://www.apache.org/licenses/LICENSE-2.0).
-/
module

public import ElligatorPrimeJ0.Defs
public import ElligatorPrimeJ0.Encoding
import Mathlib.Tactic

/-!
# Case II: reducible cubic (Theorem 3)

Formalizes ePrint 2026/3058, Lemma 11, Lemma 12 and Theorem 13: for a nonzero rational root `r`
of `g`, the root involution `ρ_{p,r}(x) = (-a x + r (3 r^2 + 2 a))/(3 r x + a)` is a non-affine
Möbius involution with `(3 r x + a)^3 g(ρ_{p,r}(x)) = -ν^3 g(x)`, `ν = 3 r^2 + a`, fixing `r` and
exchanging the other two roots; the resulting encoding is injective on the squares with an
explicit decoder and exactly `(q + 1)/2` image points.
-/

@[expose] public section

namespace ElligatorPrimeJ0

open Polynomial

variable {K : Type*} [Field K]

/-- Small-characteristic facts from `ringChar K > 3`. -/
theorem char_gt_three_facts (hK : 3 < ringChar K) :
    ringChar K ≠ 2 ∧ (2 : K) ≠ 0 ∧ (3 : K) ≠ 0 := by
  have h2 : (2 : K) ≠ 0 := by
    intro h
    have : ((2 : ℕ) : K) = 0 := by exact_mod_cast h
    rw [ringChar.spec] at this
    have := Nat.le_of_dvd (by norm_num) this; omega
  have h3 : (3 : K) ≠ 0 := by
    intro h
    have : ((3 : ℕ) : K) = 0 := by exact_mod_cast h
    rw [ringChar.spec] at this
    have := Nat.le_of_dvd (by norm_num) this; omega
  exact ⟨by omega, h2, h3⟩

/-- Roots of `g` are simple when the discriminant is nonzero. -/
theorem simple_root_of_disc {a b θ : K} (hdisc : 4 * a ^ 3 + 27 * b ^ 2 ≠ 0)
    (hθ : wg a b θ = 0) : 3 * θ ^ 2 + a ≠ 0 := by
  intro h; apply hdisc; unfold wg at hθ
  linear_combination (-27 * a * θ + 27 * b - 27 * θ ^ 3) * hθ +
    (4 * a ^ 2 + 15 * a * θ ^ 2 + 9 * θ ^ 4) * h

theorem case2_proof [Fintype K] [DecidableEq K] (hK : 3 < ringChar K)
    {a b r : K} (hdisc : 4 * a ^ 3 + 27 * b ^ 2 ≠ 0) (hr0 : r ≠ 0) (hr : wg a b r = 0) :
    let ν := 3 * r ^ 2 + a; let α := -a; let β := r * (3 * r ^ 2 + 2 * a); let γ := 3 * r
    ν ≠ 0 ∧ γ ≠ 0 ∧ α * a - β * γ = -ν ^ 2 ∧ mobCubic a b α β γ a = C (-ν ^ 3) * gpoly a b ∧
    (∀ x, γ * x + a ≠ 0 → γ * mob α β γ a x + a ≠ 0 ∧ mob α β γ a (mob α β γ a x) = x) ∧
    mob α β γ a r = r ∧ (∀ θ, wg a b θ = 0 → θ ≠ r → γ * θ + a ≠ 0 ∧
      wg a b (mob α β γ a θ) = 0 ∧ mob α β γ a θ ≠ r ∧ mob α β γ a θ ≠ θ) ∧
    ∀ D : K, ¬ IsSquare D → ∀ sgn : K → Bool, (∀ y : K, y ≠ 0 → sgn (-y) = !sgn y) →
      let w := -a / γ
      (∀ t : K, t ≠ 0 → t ≠ 1 → t ≠ D → wg a b (epX w D t) ≠ 0 → wg a b (epX w D (D / t)) ≠ 0 →
        fourProd a b (epX w D t) (epX w D (D / t)) (mob α β γ a (epX w D t))
          (mob α β γ a (epX w D (D / t))) = -1) ∧
      (∀ t x y, IsSquare t → epEnc a b α β γ a D sgn t = some (x, y) → (swc a b).Nonsingular x y) ∧
      IsInvEncoding {t | IsSquare t} (epPt a b α β γ a D sgn) (epDecPt a b α β γ a D sgn) ∧
      (epPt a b α β γ a D sgn '' {t | IsSquare t}).ncard = (Fintype.card K + 1) / 2 := by
  intro ν α β γ
  obtain ⟨hK2, h2, h3⟩ := char_gt_three_facts hK
  have hb : b = -r ^ 3 - a * r := by unfold wg at hr; linear_combination hr
  have hν : ν ≠ 0 := by
    intro h; apply hdisc; rw [hb]
    have ha : a = -3 * r ^ 2 := by linear_combination h
    rw [ha]; ring
  have hγ : γ ≠ 0 := mul_ne_zero h3 hr0
  have hdet : α * a - β * γ = -ν ^ 2 := by simp only [α, β, γ, ν]; ring
  have hdet0 : α * a - β * γ ≠ 0 := by rw [hdet]; exact neg_ne_zero.mpr (pow_ne_zero 2 hν)
  have hcub : mobCubic a b α β γ a = C (-ν ^ 3) * gpoly a b := by
    simp only [mobCubic, gpoly, α, β, γ, ν, hb, map_neg, map_add, map_mul, map_pow, map_sub,
      map_ofNat]
    ring
  have hρ := mob_cubic_eval hcub
  -- involution
  have hinvol : ∀ x, γ * x + a ≠ 0 → γ * mob α β γ a x + a ≠ 0 ∧ mob α β γ a (mob α β γ a x) = x := by
    intro x hx
    have e1 : γ * mob α β γ a x + a = ν ^ 2 / (γ * x + a) := by
      unfold mob; set u := γ * x + a; field_simp; simp only [u, α, β, γ, ν]; ring
    have hm : γ * mob α β γ a x + a ≠ 0 := by
      rw [e1]; exact div_ne_zero (pow_ne_zero 2 hν) hx
    refine ⟨hm, ?_⟩
    have e2 : α * mob α β γ a x + β = x * ν ^ 2 / (γ * x + a) := by
      unfold mob; set u := γ * x + a; field_simp; simp only [u, α, β, γ, ν]; ring
    have : mob α β γ a (mob α β γ a x) = (α * mob α β γ a x + β) / (γ * mob α β γ a x + a) := rfl
    rw [this, e1, e2, div_div_div_cancel_right₀ hx, mul_div_assoc, div_self (pow_ne_zero 2 hν),
      mul_one]
  have hfix : mob α β γ a r = r := by
    unfold mob
    have : γ * r + a = ν := by simp only [γ, ν]; ring
    rw [this, div_eq_iff hν]; simp only [α, β, ν]; ring
  have hroots : ∀ θ, wg a b θ = 0 → θ ≠ r → γ * θ + a ≠ 0 ∧
      wg a b (mob α β γ a θ) = 0 ∧ mob α β γ a θ ≠ r ∧ mob α β γ a θ ≠ θ := by
    intro θ hθ hθr
    have hsub : θ - r ≠ 0 := sub_ne_zero.mpr hθr
    have hQ : θ ^ 2 + θ * r + r ^ 2 + a = 0 := by
      have : (θ - r) * (θ ^ 2 + θ * r + r ^ 2 + a) = 0 := by
        unfold wg at hθ hr; linear_combination hθ - hr
      rcases mul_eq_zero.mp this with h | h
      · exact absurd h hsub
      · exact h
    have hH : γ * θ + a = -(θ - r) ^ 2 := by simp only [γ]; linear_combination hQ
    have hH0 : γ * θ + a ≠ 0 := by rw [hH]; exact neg_ne_zero.mpr (pow_ne_zero 2 hsub)
    have hg : wg a b (mob α β γ a θ) = 0 := by
      have := hρ θ hH0
      rw [hθ, mul_zero] at this
      exact (mul_eq_zero.mp this).resolve_left (pow_ne_zero 3 hH0)
    refine ⟨hH0, hg, ?_, ?_⟩
    · intro h
      apply hθr
      have := (hinvol θ hH0).2
      rw [h, hfix] at this
      exact this.symm
    · intro h
      have e : (θ - r) * (3 * r * θ + 3 * r ^ 2 + 2 * a) = 0 := by
        have h' : α * θ + β = θ * (γ * θ + a) := by
          unfold mob at h; rw [div_eq_iff hH0] at h; exact h
        simp only [α, β, γ] at h'; linear_combination -h'
      have hL : 3 * r * θ + 3 * r ^ 2 + 2 * a = 0 := (mul_eq_zero.mp e).resolve_left hsub
      have h4 : ν * (3 * r ^ 2 + 4 * a) = 0 := by
        simp only [ν]; linear_combination 9 * r ^ 2 * hQ - (3 * r * θ - 2 * a) * hL
      have h5 : 3 * r ^ 2 + 4 * a = 0 := (mul_eq_zero.mp h4).resolve_left hν
      apply hdisc
      rw [hb]
      linear_combination (a + 3 * r ^ 2) ^ 2 * h5
  refine ⟨hν, hγ, hdet, hcub, hinvol, hfix, hroots, ?_⟩
  intro D hD sgn hsgn w
  have hc : -ν ^ 3 ≠ 0 := neg_ne_zero.mpr (pow_ne_zero 3 hν)
  have hD0 : D ≠ 0 := by rintro rfl; exact hD ⟨0, by ring⟩
  have hD1 : D ≠ 1 := by rintro rfl; exact hD ⟨1, by ring⟩
  obtain ⟨hns, henc, hcard⟩ := ep_encoding hK2 hγ hdet0 hc hρ hD
    (fun θ hθ => simple_root_of_disc hdisc hθ) sgn hsgn
  refine ⟨?_, fun t x y ht he => (hns t x y ht he).1, henc, hcard⟩
  intro t ht0 ht1 htD hg1 hg2
  obtain ⟨hH1, hH2, hprod, -, -⟩ := ep_branch_data (η := a) hγ hD0 hD1 ht1 htD
  simp only [ht0, ite_false] at hH1 hH2 hprod
  have hnsq : ¬ IsSquare (γ ^ 2 * D) := by
    rintro ⟨q, hq⟩; apply hD; refine ⟨q / γ, ?_⟩; field_simp; linear_combination hq
  exact parity_of_mob hc hρ hg1 hg2 hH1 hH2 (by rw [hprod]; exact hnsq)

end ElligatorPrimeJ0
