/-
Copyright 2026 Saurabh Kumar.
Licensed under the Apache License, Version 2.0 (http://www.apache.org/licenses/LICENSE-2.0).
-/
module

public import ElligatorPrimeJ0.Defs
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Data.Set.Card

/-!
# Isogeny transport of injective encodings (Theorem 8)

If `φ : G' →+ G` and `φ̂ : G →+ G'` satisfy `φ̂ ∘ φ = [d]`, `φ ∘ φ̂ = [d]`, both groups have
order `N` and `d * d⁻¹ ≡ 1 (mod N)`, then `φ` is a bijection with inverse `y ↦ φ̂ (d⁻¹ • y)`, and
it transports injective, explicitly invertible encodings.
-/

@[expose] public section

namespace ElligatorPrimeJ0

/-- In a group of order `N`, `n • x` only depends on `n mod N`. -/
theorem nsmul_mod_card {G : Type*} [AddCommGroup G] {N : ℕ} (hG : Nat.card G = N) (n : ℕ)
    (x : G) : n • x = (n % N) • x := by
  conv_lhs => rw [← Nat.mod_add_div n N]
  rw [add_nsmul, mul_nsmul', ← hG, card_nsmul_eq_zero', add_zero]

theorem nsmul_of_modEq_one {G : Type*} [AddCommGroup G] {N n : ℕ} (hG : Nat.card G = N)
    (hn : n ≡ 1 [MOD N]) (z : G) : n • z = z := by
  rw [nsmul_mod_card hG, hn, ← nsmul_mod_card hG, one_nsmul]

theorem transport_proof {G' G S : Type*} [AddCommGroup G'] [AddCommGroup G]
    {N d dinv : ℕ} (hG' : Nat.card G' = N)
    (hG : Nat.card G = N) (φ : G' →+ G) (φh : G →+ G') (h1 : ∀ x, φh (φ x) = d • x)
    (h2 : ∀ y, φ (φh y) = d • y) (hinv : d * dinv ≡ 1 [MOD N]) :
    Function.Bijective φ ∧ (∀ y, φ (φh (dinv • y)) = y) ∧ (∀ x, φh (dinv • φ x) = x) ∧
    ∀ (T : Set S) (ι' : S → G') (dec' : G' → Option S), IsInvEncoding T ι' dec' →
      IsInvEncoding T (φ ∘ ι') (fun y => dec' (φh (dinv • y))) ∧
        ((φ ∘ ι') '' T).ncard = T.ncard := by
  have hR : ∀ y, φ (φh (dinv • y)) = y := by
    intro y; rw [map_nsmul, map_nsmul, h2, smul_smul, mul_comm, nsmul_of_modEq_one hG hinv]
  have hL : ∀ x, φh (dinv • φ x) = x := by
    intro x; rw [map_nsmul, h1, smul_smul, mul_comm, nsmul_of_modEq_one hG' hinv]
  have hinj : Function.Injective φ := fun x x' h => by rw [← hL x, ← hL x', h]
  refine ⟨⟨hinj, fun y => ⟨_, hR y⟩⟩, hR, hL, ?_⟩
  intro T ι' dec' ⟨hinj', hdec, hrej⟩
  refine ⟨⟨hinj.comp_injOn hinj', fun t ht => ?_, fun P t hP => ?_⟩, ?_⟩
  · simp only [Function.comp_apply, hL]; exact hdec t ht
  · obtain ⟨ht, he⟩ := hrej _ t hP
    exact ⟨ht, by simp only [Function.comp_apply, he, hR]⟩
  · exact (hinj.comp_injOn hinj').ncard_image

end ElligatorPrimeJ0
