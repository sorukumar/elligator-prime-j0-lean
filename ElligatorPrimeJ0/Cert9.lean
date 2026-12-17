/-
Copyright 2026 Saurabh Kumar.
Licensed under the Apache License, Version 2.0 (http://www.apache.org/licenses/LICENSE-2.0).
-/
module

public import ElligatorPrimeJ0.Iso7
public import ElligatorPrimeJ0.Encoding
public import ElligatorPrimeJ0.CaseTwo
public import ElligatorPrimeJ0.Transport
public import ElligatorPrimeJ0.Arith
import Mathlib.Tactic

/-!
# Certified `j = 0` encodings (Theorem 9, conditional part)

`j0cert_of`: over `𝔽_p` (`p > 23` prime), if `-b`'s cube root `x0` exists, `b` and `D` are
nonsquares, the Case I Möbius identity holds on `E' = E_{-30 x0^2, 253 b}`, and `#E_b(𝔽_p) = r` with
`gcd(3, r) = 1`, then `ψ̂ ∘ (Elligator Prime on E')` is an injective, explicitly invertible encoding
into `E_b(𝔽_p)` with image of size `(p + 1)/2`. The point count of `E'` equals `r` because `ψ` and
`ψ̂` are both injective (`ψ̂ ∘ ψ = [3]` with `3 ∤ r`; `ker ψ̂ = O` because `b` is a nonsquare).
-/

@[expose] public section

namespace ElligatorPrimeJ0

open WeierstrassCurve.Affine WeierstrassCurve.Affine.Point Polynomial

variable {K : Type*} [Field K]

theorem point_finite [Finite K] (a b : K) : Finite (swc a b).Point := by
  refine Finite.of_injective (ofPoint (a := a) (b := b)) ?_
  rintro (_ | ⟨x, y, h⟩) (_ | ⟨x', y', h'⟩) e
  · rfl
  · exact absurd e (by simp [ofPoint])
  · exact absurd e (by simp [ofPoint])
  · simp only [ofPoint, Option.some.injEq, Prod.mk.injEq] at e
    exact pt_congr e.1 e.2

theorem mobCubic_eq (a b α β γ η : K) : mobCubic a b α β γ η =
    C (α ^ 3 + a * α * γ ^ 2 + b * γ ^ 3) * X ^ 3 +
    C (3 * α ^ 2 * β + a * (β * γ ^ 2 + 2 * α * γ * η) + 3 * b * γ ^ 2 * η) * X ^ 2 +
    C (3 * α * β ^ 2 + a * (α * η ^ 2 + 2 * β * γ * η) + 3 * b * γ * η ^ 2) * X +
    C (β ^ 3 + a * β * η ^ 2 + b * η ^ 3) := by
  simp only [mobCubic, map_add, map_mul, map_pow, map_ofNat]; ring

theorem mobCubic_of_coeffs {a b α β γ η c : K} (e3 : α ^ 3 + a * α * γ ^ 2 + b * γ ^ 3 = c)
    (e2 : 3 * α ^ 2 * β + a * (β * γ ^ 2 + 2 * α * γ * η) + 3 * b * γ ^ 2 * η = 0)
    (e1 : 3 * α * β ^ 2 + a * (α * η ^ 2 + 2 * β * γ * η) + 3 * b * γ * η ^ 2 = c * a)
    (e0 : β ^ 3 + a * β * η ^ 2 + b * η ^ 3 = c * b) : mobCubic a b α β γ η = C c * gpoly a b := by
  rw [mobCubic_eq, e3, e2, e1, e0, gpoly]; simp only [_root_.map_mul, _root_.map_zero]; ring

theorem j0cert_of {p r : ℕ} [Fact p.Prime] {b x0 α β η D c : ZMod p} (hp : 23 < p)
    (hb : b ≠ 0) (hx0 : x0 ^ 3 = -4 * b) (hD : ¬ IsSquare D) (hbs : ¬ IsSquare b) (hc : c ≠ 0)
    (hdet : α * η - β * 1 ≠ 0)
    (hcub : mobCubic (-30 * x0 ^ 2) (253 * b) α β 1 η = C c * gpoly (-30 * x0 ^ 2) (253 * b))
    (hdisc : 4 * (-30 * x0 ^ 2) ^ 3 + 27 * (253 * b) ^ 2 ≠ 0)
    (hr : Nat.card (swc (0 : ZMod p) b).Point = r) (hcop : Nat.Coprime 3 r)
    (hinv : 3 * ((2 * r + 1) / 3) ≡ 1 [MOD r]) : J0Certified p r b x0 α β η D := by
  have hK : ringChar (ZMod p) ∉ ({2, 3, 5, 11, 23} : Finset ℕ) := by
    rw [ZMod.ringChar_zmod_n]; intro h; simp at h; omega
  have hK2 : ringChar (ZMod p) ≠ 2 := by rw [ZMod.ringChar_zmod_n]; omega
  obtain ⟨h2, h3, -, -, -⟩ := char_facts hK
  refine ⟨hD, fun sgn hsgn => ?_⟩
  obtain ⟨-, henc, hcard⟩ := ep_encoding hK2 one_ne_zero hdet hc (mob_cubic_eval hcub) hD
    (fun θ hθ => simple_root_of_disc hdisc hθ) sgn hsgn
  have := point_finite (0 : ZMod p) b
  have := point_finite (-30 * x0 ^ 2) (253 * b)
  let φ : (swc (-30 * x0 ^ 2) (253 * b)).Point →+ (swc 0 b).Point :=
    { toFun := dualPt b x0, map_zero' := rfl, map_add' := dualPt_add h2 h3 hb hx0 }
  let φh : (swc 0 b).Point →+ (swc (-30 * x0 ^ 2) (253 * b)).Point :=
    { toFun := isoPt b x0, map_zero' := rfl, map_add' := isoPt_add h2 h3 hb hx0 }
  -- `ψ` is injective
  have hinjψ : Function.Injective φh := by
    rw [injective_iff_map_eq_zero]
    intro P hP
    have h3P : 3 • P = 0 := by
      rw [← dual_iso_three h2 h3 hb hx0]; change dualPt b x0 (φh P) = 0; rw [hP]; rfl
    have hd := addOrderOf_dvd_of_nsmul_eq_zero h3P
    have hd' := addOrderOf_dvd_natCard P
    rw [hr] at hd'
    have : addOrderOf P = 1 := Nat.eq_one_of_dvd_coprimes hcop hd hd'
    exact AddMonoid.addOrderOf_eq_one_iff.mp this
  -- `ψ̂` is injective
  have hinjψ' : Function.Injective φ := by
    rw [injective_iff_map_eq_zero]
    intro Q hQ
    rcases (dualPt_ker h2 h3 hb hx0 Q).mp hQ with h0 | ⟨y, h, rfl⟩
    · exact h0
    · exfalso; apply hbs
      have := (swc_nonsingular_iff.mp h).1
      exact ⟨y, by rw [← sq]; linear_combination -this - 63 * hx0⟩
  have hcard' : Nat.card (swc (-30 * x0 ^ 2) (253 * b)).Point = r := by
    rw [← hr]
    exact le_antisymm (Nat.card_le_card_of_injective _ hinjψ')
      (Nat.card_le_card_of_injective _ hinjψ)
  obtain ⟨-, -, -, htr⟩ := transport_proof (S := ZMod p) hcard' hr φ φh
    (fun x => iso_dual_three h2 h3 hb hx0 x) (fun y => dual_iso_three h2 h3 hb hx0 y) hinv
  obtain ⟨henc', hnc⟩ := htr _ _ _ henc
  refine ⟨henc', ?_⟩
  change ((φ ∘ epPt (-30 * x0 ^ 2) (253 * b) α β 1 η D sgn) '' {t | IsSquare t}).ncard = _
  rw [hnc, ← henc.1.ncard_image, hcard, ZMod.card]


theorem not_square_of_pmod {p : ℕ} [Fact p.Prime] (a : ℕ) (ha : (a : ZMod p) ≠ 0)
    (hb : p / 2 < 2 ^ 400) (h : pmod p 400 a (p / 2) % p ≠ 1) : ¬ IsSquare (a : ZMod p) := by
  have h1 : (1 : ℕ) < p := (Fact.out : p.Prime).one_lt
  have : Fact (1 < p) := ⟨h1⟩
  rw [ZMod.euler_criterion p ha, ← Nat.cast_pow, ← ZMod.natCast_mod, ← pmod_spec _ _ _ _ hb]
  intro e; apply h
  have := congrArg ZMod.val e
  rwa [ZMod.val_natCast, ZMod.val_one] at this

set_option exponentiation.threshold 600 in
theorem secp_facts :
    ((3 : ℕ) : ZMod secpP) ≠ 0 ∧
    pmod secpP 400 3 (secpP / 2) % secpP ≠ 1 ∧
    ((7 : ℕ) : ZMod secpP) ≠ 0 ∧
    pmod secpP 400 7 (secpP / 2) % secpP ≠ 1 ∧
    (7 : ZMod secpP) ≠ 0 ∧
    (secpX0 : ZMod secpP) ^ 3 = -4 * 7 ∧
    (0x61dfe8a17539f5237795f590626fa002ca0b413781dfaf3dbcb2ffaca731b28d : ZMod secpP) ≠ 0 ∧
    (0xaa43a78c26fbf97e023de81405700401faa5b203ce958c2daabb80ea0b9042c7 : ZMod secpP) * (0x86f360c0d26c4f662218fe3289b692dcb0c6b339160d2d34acb6003e6426717e : ZMod secpP) - (0x152d108e9f2208f4358371c85051f0d0f8714676992504c9c01c17eab36c1711 : ZMod secpP) * 1 ≠ 0 ∧
    (0xaa43a78c26fbf97e023de81405700401faa5b203ce958c2daabb80ea0b9042c7 : ZMod secpP) ^ 3 + (-30 * (secpX0 : ZMod secpP) ^ 2) * (0xaa43a78c26fbf97e023de81405700401faa5b203ce958c2daabb80ea0b9042c7 : ZMod secpP) * (1 : ZMod secpP) ^ 2 + (253 * (7 : ZMod secpP)) * (1 : ZMod secpP) ^ 3 = (0x61dfe8a17539f5237795f590626fa002ca0b413781dfaf3dbcb2ffaca731b28d : ZMod secpP) ∧
    3 * (0xaa43a78c26fbf97e023de81405700401faa5b203ce958c2daabb80ea0b9042c7 : ZMod secpP) ^ 2 * (0x152d108e9f2208f4358371c85051f0d0f8714676992504c9c01c17eab36c1711 : ZMod secpP) + (-30 * (secpX0 : ZMod secpP) ^ 2) * ((0x152d108e9f2208f4358371c85051f0d0f8714676992504c9c01c17eab36c1711 : ZMod secpP) * (1 : ZMod secpP) ^ 2 + 2 * (0xaa43a78c26fbf97e023de81405700401faa5b203ce958c2daabb80ea0b9042c7 : ZMod secpP) * (1 : ZMod secpP) * (0x86f360c0d26c4f662218fe3289b692dcb0c6b339160d2d34acb6003e6426717e : ZMod secpP)) + 3 * (253 * (7 : ZMod secpP)) * (1 : ZMod secpP) ^ 2 * (0x86f360c0d26c4f662218fe3289b692dcb0c6b339160d2d34acb6003e6426717e : ZMod secpP) = 0 ∧
    3 * (0xaa43a78c26fbf97e023de81405700401faa5b203ce958c2daabb80ea0b9042c7 : ZMod secpP) * (0x152d108e9f2208f4358371c85051f0d0f8714676992504c9c01c17eab36c1711 : ZMod secpP) ^ 2 + (-30 * (secpX0 : ZMod secpP) ^ 2) * ((0xaa43a78c26fbf97e023de81405700401faa5b203ce958c2daabb80ea0b9042c7 : ZMod secpP) * (0x86f360c0d26c4f662218fe3289b692dcb0c6b339160d2d34acb6003e6426717e : ZMod secpP) ^ 2 + 2 * (0x152d108e9f2208f4358371c85051f0d0f8714676992504c9c01c17eab36c1711 : ZMod secpP) * (1 : ZMod secpP) * (0x86f360c0d26c4f662218fe3289b692dcb0c6b339160d2d34acb6003e6426717e : ZMod secpP)) + 3 * (253 * (7 : ZMod secpP)) * (1 : ZMod secpP) * (0x86f360c0d26c4f662218fe3289b692dcb0c6b339160d2d34acb6003e6426717e : ZMod secpP) ^ 2 = (0x61dfe8a17539f5237795f590626fa002ca0b413781dfaf3dbcb2ffaca731b28d : ZMod secpP) * (-30 * (secpX0 : ZMod secpP) ^ 2) ∧
    (0x152d108e9f2208f4358371c85051f0d0f8714676992504c9c01c17eab36c1711 : ZMod secpP) ^ 3 + (-30 * (secpX0 : ZMod secpP) ^ 2) * (0x152d108e9f2208f4358371c85051f0d0f8714676992504c9c01c17eab36c1711 : ZMod secpP) * (0x86f360c0d26c4f662218fe3289b692dcb0c6b339160d2d34acb6003e6426717e : ZMod secpP) ^ 2 + (253 * (7 : ZMod secpP)) * (0x86f360c0d26c4f662218fe3289b692dcb0c6b339160d2d34acb6003e6426717e : ZMod secpP) ^ 3 = (0x61dfe8a17539f5237795f590626fa002ca0b413781dfaf3dbcb2ffaca731b28d : ZMod secpP) * (253 * (7 : ZMod secpP)) ∧
    4 * (-30 * (secpX0 : ZMod secpP) ^ 2) ^ 3 + 27 * (253 * (7 : ZMod secpP)) ^ 2 ≠ 0 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (try unfold secpP) <;> (try unfold secpX0) <;> decide +kernel

set_option exponentiation.threshold 600 in
theorem secp_cert [Fact secpP.Prime] (h : Nat.card (swc (0 : ZMod secpP) 7).Point = secpR) :
    J0Certified secpP secpR 7 secpX0
      0xaa43a78c26fbf97e023de81405700401faa5b203ce958c2daabb80ea0b9042c7 0x152d108e9f2208f4358371c85051f0d0f8714676992504c9c01c17eab36c1711
      0x86f360c0d26c4f662218fe3289b692dcb0c6b339160d2d34acb6003e6426717e 3 := by
  obtain ⟨f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13⟩ := secp_facts
  have hp : 23 < secpP := by simp only [secpP]; norm_num
  have hb2 : secpP / 2 < 2 ^ 400 := by simp only [secpP]; norm_num
  have hD : ¬ IsSquare (3 : ZMod secpP) := by exact_mod_cast not_square_of_pmod 3 f1 hb2 f2
  have hbs : ¬ IsSquare (7 : ZMod secpP) := by exact_mod_cast not_square_of_pmod 7 f3 hb2 f4
  exact j0cert_of (c := 0x61dfe8a17539f5237795f590626fa002ca0b413781dfaf3dbcb2ffaca731b28d) hp f5 f6 hD hbs f7 f8 (mobCubic_of_coeffs f9 f10 f11 f12) f13 h
    (by simp only [secpR]; norm_num) (by simp only [secpR]; decide +kernel)

set_option exponentiation.threshold 600 in
theorem pallas_facts :
    ((5 : ℕ) : ZMod pallasP) ≠ 0 ∧
    pmod pallasP 400 5 (pallasP / 2) % pallasP ≠ 1 ∧
    ((5 : ℕ) : ZMod pallasP) ≠ 0 ∧
    pmod pallasP 400 5 (pallasP / 2) % pallasP ≠ 1 ∧
    (5 : ZMod pallasP) ≠ 0 ∧
    (pallasX0 : ZMod pallasP) ^ 3 = -4 * 5 ∧
    (0x28250e571d23c635de27ffeb4450ccc9838b4d8b1e0dfffb078ced2db71faee7 : ZMod pallasP) ≠ 0 ∧
    (0x22f1fd228f2d8646e01dc1ec9f6b97ee021aa088d1a3da3a447809cff8a732d6 : ZMod pallasP) * (0x2bbde48b80bbecd853a7c01d2130522c06b5f2f78a38545cbb6f880d3b54aaf1 : ZMod pallasP) - (0x811c364e5a384341894b9d0c81257c0e7c066c808b7e1dfdb93c3ae7728ab19 : ZMod pallasP) * 1 ≠ 0 ∧
    (0x22f1fd228f2d8646e01dc1ec9f6b97ee021aa088d1a3da3a447809cff8a732d6 : ZMod pallasP) ^ 3 + (-30 * (pallasX0 : ZMod pallasP) ^ 2) * (0x22f1fd228f2d8646e01dc1ec9f6b97ee021aa088d1a3da3a447809cff8a732d6 : ZMod pallasP) * (1 : ZMod pallasP) ^ 2 + (253 * (5 : ZMod pallasP)) * (1 : ZMod pallasP) ^ 3 = (0x28250e571d23c635de27ffeb4450ccc9838b4d8b1e0dfffb078ced2db71faee7 : ZMod pallasP) ∧
    3 * (0x22f1fd228f2d8646e01dc1ec9f6b97ee021aa088d1a3da3a447809cff8a732d6 : ZMod pallasP) ^ 2 * (0x811c364e5a384341894b9d0c81257c0e7c066c808b7e1dfdb93c3ae7728ab19 : ZMod pallasP) + (-30 * (pallasX0 : ZMod pallasP) ^ 2) * ((0x811c364e5a384341894b9d0c81257c0e7c066c808b7e1dfdb93c3ae7728ab19 : ZMod pallasP) * (1 : ZMod pallasP) ^ 2 + 2 * (0x22f1fd228f2d8646e01dc1ec9f6b97ee021aa088d1a3da3a447809cff8a732d6 : ZMod pallasP) * (1 : ZMod pallasP) * (0x2bbde48b80bbecd853a7c01d2130522c06b5f2f78a38545cbb6f880d3b54aaf1 : ZMod pallasP)) + 3 * (253 * (5 : ZMod pallasP)) * (1 : ZMod pallasP) ^ 2 * (0x2bbde48b80bbecd853a7c01d2130522c06b5f2f78a38545cbb6f880d3b54aaf1 : ZMod pallasP) = 0 ∧
    3 * (0x22f1fd228f2d8646e01dc1ec9f6b97ee021aa088d1a3da3a447809cff8a732d6 : ZMod pallasP) * (0x811c364e5a384341894b9d0c81257c0e7c066c808b7e1dfdb93c3ae7728ab19 : ZMod pallasP) ^ 2 + (-30 * (pallasX0 : ZMod pallasP) ^ 2) * ((0x22f1fd228f2d8646e01dc1ec9f6b97ee021aa088d1a3da3a447809cff8a732d6 : ZMod pallasP) * (0x2bbde48b80bbecd853a7c01d2130522c06b5f2f78a38545cbb6f880d3b54aaf1 : ZMod pallasP) ^ 2 + 2 * (0x811c364e5a384341894b9d0c81257c0e7c066c808b7e1dfdb93c3ae7728ab19 : ZMod pallasP) * (1 : ZMod pallasP) * (0x2bbde48b80bbecd853a7c01d2130522c06b5f2f78a38545cbb6f880d3b54aaf1 : ZMod pallasP)) + 3 * (253 * (5 : ZMod pallasP)) * (1 : ZMod pallasP) * (0x2bbde48b80bbecd853a7c01d2130522c06b5f2f78a38545cbb6f880d3b54aaf1 : ZMod pallasP) ^ 2 = (0x28250e571d23c635de27ffeb4450ccc9838b4d8b1e0dfffb078ced2db71faee7 : ZMod pallasP) * (-30 * (pallasX0 : ZMod pallasP) ^ 2) ∧
    (0x811c364e5a384341894b9d0c81257c0e7c066c808b7e1dfdb93c3ae7728ab19 : ZMod pallasP) ^ 3 + (-30 * (pallasX0 : ZMod pallasP) ^ 2) * (0x811c364e5a384341894b9d0c81257c0e7c066c808b7e1dfdb93c3ae7728ab19 : ZMod pallasP) * (0x2bbde48b80bbecd853a7c01d2130522c06b5f2f78a38545cbb6f880d3b54aaf1 : ZMod pallasP) ^ 2 + (253 * (5 : ZMod pallasP)) * (0x2bbde48b80bbecd853a7c01d2130522c06b5f2f78a38545cbb6f880d3b54aaf1 : ZMod pallasP) ^ 3 = (0x28250e571d23c635de27ffeb4450ccc9838b4d8b1e0dfffb078ced2db71faee7 : ZMod pallasP) * (253 * (5 : ZMod pallasP)) ∧
    4 * (-30 * (pallasX0 : ZMod pallasP) ^ 2) ^ 3 + 27 * (253 * (5 : ZMod pallasP)) ^ 2 ≠ 0 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (try unfold pallasP) <;> (try unfold pallasX0) <;> decide +kernel

set_option exponentiation.threshold 600 in
theorem pallas_cert [Fact pallasP.Prime] (h : Nat.card (swc (0 : ZMod pallasP) 5).Point = pallasR) :
    J0Certified pallasP pallasR 5 pallasX0
      0x22f1fd228f2d8646e01dc1ec9f6b97ee021aa088d1a3da3a447809cff8a732d6 0x811c364e5a384341894b9d0c81257c0e7c066c808b7e1dfdb93c3ae7728ab19
      0x2bbde48b80bbecd853a7c01d2130522c06b5f2f78a38545cbb6f880d3b54aaf1 5 := by
  obtain ⟨f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13⟩ := pallas_facts
  have hp : 23 < pallasP := by simp only [pallasP]; norm_num
  have hb2 : pallasP / 2 < 2 ^ 400 := by simp only [pallasP]; norm_num
  have hD : ¬ IsSquare (5 : ZMod pallasP) := by exact_mod_cast not_square_of_pmod 5 f1 hb2 f2
  have hbs : ¬ IsSquare (5 : ZMod pallasP) := by exact_mod_cast not_square_of_pmod 5 f3 hb2 f4
  exact j0cert_of (c := 0x28250e571d23c635de27ffeb4450ccc9838b4d8b1e0dfffb078ced2db71faee7) hp f5 f6 hD hbs f7 f8 (mobCubic_of_coeffs f9 f10 f11 f12) f13 h
    (by simp only [pallasR]; norm_num) (by simp only [pallasR]; decide +kernel)

set_option exponentiation.threshold 600 in
theorem vesta_facts :
    ((5 : ℕ) : ZMod pallasR) ≠ 0 ∧
    pmod pallasR 400 5 (pallasR / 2) % pallasR ≠ 1 ∧
    ((5 : ℕ) : ZMod pallasR) ≠ 0 ∧
    pmod pallasR 400 5 (pallasR / 2) % pallasR ≠ 1 ∧
    (5 : ZMod pallasR) ≠ 0 ∧
    (vestaX0 : ZMod pallasR) ^ 3 = -4 * 5 ∧
    (0x17c090212013511d6308373815d07696c74dd50a347d06186dcb43c60582e0fd : ZMod pallasR) ≠ 0 ∧
    (0xd8236e5352dd2fd28c03a0bb6eee6eb125d8e26566e6e8bcfacbfc03cae381e : ZMod pallasR) * (0x351998f26f912ebe387e1b9b5178ab2cca2971aa4672cf22fd169fd15da401ab : ZMod pallasR) - (0x19ae2f7b038b9c782c2710f2657b1c8e93dbdbe5b0547e64079f4cec8007a951 : ZMod pallasR) * 1 ≠ 0 ∧
    (0xd8236e5352dd2fd28c03a0bb6eee6eb125d8e26566e6e8bcfacbfc03cae381e : ZMod pallasR) ^ 3 + (-30 * (vestaX0 : ZMod pallasR) ^ 2) * (0xd8236e5352dd2fd28c03a0bb6eee6eb125d8e26566e6e8bcfacbfc03cae381e : ZMod pallasR) * (1 : ZMod pallasR) ^ 2 + (253 * (5 : ZMod pallasR)) * (1 : ZMod pallasR) ^ 3 = (0x17c090212013511d6308373815d07696c74dd50a347d06186dcb43c60582e0fd : ZMod pallasR) ∧
    3 * (0xd8236e5352dd2fd28c03a0bb6eee6eb125d8e26566e6e8bcfacbfc03cae381e : ZMod pallasR) ^ 2 * (0x19ae2f7b038b9c782c2710f2657b1c8e93dbdbe5b0547e64079f4cec8007a951 : ZMod pallasR) + (-30 * (vestaX0 : ZMod pallasR) ^ 2) * ((0x19ae2f7b038b9c782c2710f2657b1c8e93dbdbe5b0547e64079f4cec8007a951 : ZMod pallasR) * (1 : ZMod pallasR) ^ 2 + 2 * (0xd8236e5352dd2fd28c03a0bb6eee6eb125d8e26566e6e8bcfacbfc03cae381e : ZMod pallasR) * (1 : ZMod pallasR) * (0x351998f26f912ebe387e1b9b5178ab2cca2971aa4672cf22fd169fd15da401ab : ZMod pallasR)) + 3 * (253 * (5 : ZMod pallasR)) * (1 : ZMod pallasR) ^ 2 * (0x351998f26f912ebe387e1b9b5178ab2cca2971aa4672cf22fd169fd15da401ab : ZMod pallasR) = 0 ∧
    3 * (0xd8236e5352dd2fd28c03a0bb6eee6eb125d8e26566e6e8bcfacbfc03cae381e : ZMod pallasR) * (0x19ae2f7b038b9c782c2710f2657b1c8e93dbdbe5b0547e64079f4cec8007a951 : ZMod pallasR) ^ 2 + (-30 * (vestaX0 : ZMod pallasR) ^ 2) * ((0xd8236e5352dd2fd28c03a0bb6eee6eb125d8e26566e6e8bcfacbfc03cae381e : ZMod pallasR) * (0x351998f26f912ebe387e1b9b5178ab2cca2971aa4672cf22fd169fd15da401ab : ZMod pallasR) ^ 2 + 2 * (0x19ae2f7b038b9c782c2710f2657b1c8e93dbdbe5b0547e64079f4cec8007a951 : ZMod pallasR) * (1 : ZMod pallasR) * (0x351998f26f912ebe387e1b9b5178ab2cca2971aa4672cf22fd169fd15da401ab : ZMod pallasR)) + 3 * (253 * (5 : ZMod pallasR)) * (1 : ZMod pallasR) * (0x351998f26f912ebe387e1b9b5178ab2cca2971aa4672cf22fd169fd15da401ab : ZMod pallasR) ^ 2 = (0x17c090212013511d6308373815d07696c74dd50a347d06186dcb43c60582e0fd : ZMod pallasR) * (-30 * (vestaX0 : ZMod pallasR) ^ 2) ∧
    (0x19ae2f7b038b9c782c2710f2657b1c8e93dbdbe5b0547e64079f4cec8007a951 : ZMod pallasR) ^ 3 + (-30 * (vestaX0 : ZMod pallasR) ^ 2) * (0x19ae2f7b038b9c782c2710f2657b1c8e93dbdbe5b0547e64079f4cec8007a951 : ZMod pallasR) * (0x351998f26f912ebe387e1b9b5178ab2cca2971aa4672cf22fd169fd15da401ab : ZMod pallasR) ^ 2 + (253 * (5 : ZMod pallasR)) * (0x351998f26f912ebe387e1b9b5178ab2cca2971aa4672cf22fd169fd15da401ab : ZMod pallasR) ^ 3 = (0x17c090212013511d6308373815d07696c74dd50a347d06186dcb43c60582e0fd : ZMod pallasR) * (253 * (5 : ZMod pallasR)) ∧
    4 * (-30 * (vestaX0 : ZMod pallasR) ^ 2) ^ 3 + 27 * (253 * (5 : ZMod pallasR)) ^ 2 ≠ 0 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (try unfold pallasR) <;> (try unfold vestaX0) <;> decide +kernel

set_option exponentiation.threshold 600 in
theorem vesta_cert [Fact pallasR.Prime] (h : Nat.card (swc (0 : ZMod pallasR) 5).Point = pallasP) :
    J0Certified pallasR pallasP 5 vestaX0
      0xd8236e5352dd2fd28c03a0bb6eee6eb125d8e26566e6e8bcfacbfc03cae381e 0x19ae2f7b038b9c782c2710f2657b1c8e93dbdbe5b0547e64079f4cec8007a951
      0x351998f26f912ebe387e1b9b5178ab2cca2971aa4672cf22fd169fd15da401ab 5 := by
  obtain ⟨f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13⟩ := vesta_facts
  have hp : 23 < pallasR := by simp only [pallasR]; norm_num
  have hb2 : pallasR / 2 < 2 ^ 400 := by simp only [pallasR]; norm_num
  have hD : ¬ IsSquare (5 : ZMod pallasR) := by exact_mod_cast not_square_of_pmod 5 f1 hb2 f2
  have hbs : ¬ IsSquare (5 : ZMod pallasR) := by exact_mod_cast not_square_of_pmod 5 f3 hb2 f4
  exact j0cert_of (c := 0x17c090212013511d6308373815d07696c74dd50a347d06186dcb43c60582e0fd) hp f5 f6 hD hbs f7 f8 (mobCubic_of_coeffs f9 f10 f11 f12) f13 h
    (by simp only [pallasP]; norm_num) (by simp only [pallasP]; decide +kernel)

end ElligatorPrimeJ0
