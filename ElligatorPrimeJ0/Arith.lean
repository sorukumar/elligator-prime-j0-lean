/-
Copyright 2026 Saurabh Kumar.
Licensed under the Apache License, Version 2.0 (http://www.apache.org/licenses/LICENSE-2.0).
-/
module

public import ElligatorPrimeJ0.Defs
import Mathlib.Tactic

/-!
# Big-number arithmetic for the curve instantiations (Theorem 9)

Modular exponentiations with 255–381-bit exponents are certified through `pmod`, a fuel-bounded
square-and-multiply function proved equal to `a ^ b % m` (`pmod_spec`) and evaluated by the kernel
(`decide +kernel` over GMP-accelerated `Nat` arithmetic in the Lean kernel).
-/

@[expose] public section

namespace ElligatorPrimeJ0

/-- Fuel-bounded square-and-multiply: `pmod m fuel a b = a ^ b % m` when `b < 2 ^ fuel`. -/
def pmod (m : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, _, _ => 1 % m
  | fuel + 1, a, b => if b = 0 then 1 % m else
      if b % 2 = 1 then pmod m fuel (a * a % m) (b / 2) * a % m else pmod m fuel (a * a % m) (b / 2)

theorem pmod_spec (m : ℕ) : ∀ fuel a b, b < 2 ^ fuel → pmod m fuel a b = a ^ b % m := by
  intro fuel
  induction fuel with
  | zero => intro a b hb; simp at hb; subst hb; simp [pmod]
  | succ n ih =>
    intro a b hb
    unfold pmod
    have hb2 : b / 2 < 2 ^ n := by rw [pow_succ] at hb; omega
    by_cases h0 : b = 0
    · simp [h0]
    simp only [h0, ite_false, ih _ _ hb2]
    have e : a ^ b = (a * a) ^ (b / 2) * a ^ (b % 2) := by
      rw [← sq, ← pow_mul, ← pow_add, Nat.div_add_mod]
    split_ifs with h1
    · have key : ∀ x y k : ℕ, (x % m) ^ k * y % m = x ^ k * y % m := by
        intro x y k; rw [Nat.mul_mod, ← Nat.pow_mod, ← Nat.mul_mod]
      rw [e, h1, pow_one, Nat.mod_mul_mod, key]
    · rw [e, show b % 2 = 0 by omega, pow_zero, mul_one, ← Nat.pow_mod]

set_option exponentiation.threshold 600

/-- The arithmetic conjuncts of **Theorem 9**. -/
theorem curve_arith :
    (Nat.Coprime 3 secpR ∧ secpX0 ^ 3 % secpP = secpP - 28 ∧ (secpA + 30 * secpX0 ^ 2) % secpP = 0 ∧
      253 * 7 = 1771 ∧ (secpP - 7) ^ ((secpP - 1) / 3) % secpP ≠ 1 ∧ 23 < secpP) ∧
    (Nat.Coprime 3 pallasR ∧ pallasX0 ^ 3 % pallasP = pallasP - 20 ∧
      (pallasA + 30 * pallasX0 ^ 2) % pallasP = 0 ∧ 253 * 5 = 1265 ∧
      (pallasP - 5) ^ ((pallasP - 1) / 3) % pallasP ≠ 1 ∧ 23 < pallasP) ∧
    (Nat.Coprime 3 pallasP ∧ vestaX0 ^ 3 % pallasR = pallasR - 20 ∧
      (vestaA + 30 * vestaX0 ^ 2) % pallasR = 0 ∧ (pallasR - 5) ^ ((pallasR - 1) / 3) % pallasR ≠ 1) ∧
    (Nat.Coprime 11 blsR ∧ 11 ∣ blsH ∧ (blsP - 16) ^ ((blsP - 1) / 3) % blsP ≠ 1 ∧
      blsA % blsP ≠ 0 ∧ blsB % blsP ≠ 0 ∧ (4 * blsA ^ 3 + 27 * blsB ^ 2) % blsP ≠ 0) := by
  have e1 : (secpP - 7) ^ ((secpP - 1) / 3) % secpP ≠ 1 := by
    rw [← pmod_spec _ 400 _ _ (by unfold secpP; norm_num)]; decide +kernel
  have e2 : (pallasP - 5) ^ ((pallasP - 1) / 3) % pallasP ≠ 1 := by
    rw [← pmod_spec _ 400 _ _ (by unfold pallasP; norm_num)]; decide +kernel
  have e3 : (pallasR - 5) ^ ((pallasR - 1) / 3) % pallasR ≠ 1 := by
    rw [← pmod_spec _ 400 _ _ (by unfold pallasR; norm_num)]; decide +kernel
  have e4 : (blsP - 16) ^ ((blsP - 1) / 3) % blsP ≠ 1 := by
    rw [← pmod_spec _ 400 _ _ (by unfold blsP; norm_num)]; decide +kernel
  refine ⟨⟨?_, ?_, ?_, by norm_num, e1, ?_⟩, ⟨?_, ?_, ?_, by norm_num, e2, ?_⟩,
    ⟨?_, ?_, ?_, e3⟩, ⟨?_, ?_, e4, ?_, ?_, ?_⟩⟩ <;>
  · simp only [secpP, secpR, secpX0, secpA, pallasP, pallasR, pallasX0, pallasA, vestaX0, vestaA,
      blsP, blsR, blsH, blsA, blsB]
    norm_num

end ElligatorPrimeJ0
