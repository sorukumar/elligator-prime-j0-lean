/-
Copyright 2026 Saurabh Kumar.
Licensed under the Apache License, Version 2.0 (http://www.apache.org/licenses/LICENSE-2.0).
-/
module

public import ElligatorPrimeJ0.Defs
import ElligatorPrimeJ0.FourBranch
import ElligatorPrimeJ0.CaseOne
import ElligatorPrimeJ0.CaseTwo
import ElligatorPrimeJ0.NoGoJ0
import ElligatorPrimeJ0.NoGoJ1728
import ElligatorPrimeJ0.Boundary
import ElligatorPrimeJ0.Transport
import ElligatorPrimeJ0.Iso7
import ElligatorPrimeJ0.Arith
import ElligatorPrimeJ0.Cert9

/-!
# Proofs of the nine compared theorems

Restates every theorem of `Challenge.lean` verbatim and discharges it from the proof modules under
`ElligatorPrimeJ0/`.
-/

@[expose] public section

namespace ElligatorPrimeJ0
open Polynomial
variable {K : Type*} [Field K]
/-- **Theorem 1** (ePrint 2026/3058, Thm 6 & Prop 7). Four-branch principle and its inverse. -/
theorem four_branch_principle_and_inversion {ι : Type*} [Fintype K] [DecidableEq K]
    (hK2 : ringChar K ≠ 2) (hK3 : ringChar K ≠ 3) (a b : K) (sgn : K → Bool)
    (hsgn : ∀ y : K, y ≠ 0 → sgn (-y) = !sgn y) (T : Set ι) (σ : ι → ι)
    (hσT : ∀ t ∈ T, σ t ∈ T) (hσσ : ∀ t ∈ T, σ (σ t) = t) (hσ : ∀ t ∈ T, σ t ≠ t)
    (XA XB : ι → K) (hXA : Set.InjOn XA T) (hXB : Set.InjOn XB T)
    (hg : ∀ t ∈ T, wg a b (XA t) ≠ 0 ∧ wg a b (XA (σ t)) ≠ 0 ∧ wg a b (XB t) ≠ 0 ∧ wg a b (XB (σ t)) ≠ 0)
    (hpar : ∀ t ∈ T, fourProd a b (XA t) (XA (σ t)) (XB t) (XB (σ t)) = -1) :
    let e := fourBranchEnc a b sgn σ XA XB
    (∀ t ∈ T, (e t).2 ^ 2 = wg a b (e t).1 ∧ (e t).2 ≠ 0) ∧
    (∀ t ∈ T, {u | u ∈ T ∧ e u = e t} = {t, σ t}) ∧ (∀ B ⊆ T, (∀ t ∈ B, σ t ∉ B) → Set.InjOn e B) ∧
    ∀ (B : Set ι) (XAinv XBinv : K → ι) (rep : ι → ι), B ⊆ T → (∀ t ∈ B, σ t ∉ B) →
      (∀ t ∈ T, XAinv (XA t) = t) → (∀ t ∈ T, XBinv (XB t) = t) →
      (∀ t ∈ T, rep t ∈ B ∧ (rep t = t ∨ rep t = σ t)) →
      IsInvEncoding B e (fourBranchDec e sgn B XAinv XBinv rep) := by
  have _ := hK2; have _ := hK3; have _ := hσ
  exact four_branch_proof a b sgn hsgn T σ hσT hσσ XA XB hXA hXB hg hpar
/-- **Theorem 2** (ePrint 2026/3058, Lemmas 8–9, Thm 10). Case I: irreducible cubic. -/
theorem elligator_prime_case1_irreducible [Fintype K] [DecidableEq K] (hK : 3 < ringChar K)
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
  exact case1_proof hK ha hirr
/-- **Theorem 3** (ePrint 2026/3058, Lemmas 11–12, Thm 13). Case II: rational root `r ≠ 0`. -/
theorem elligator_prime_case2_reducible [Fintype K] [DecidableEq K] (hK : 3 < ringChar K)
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
  exact case2_proof hK hdisc hr0 hr
/-- **Theorem 4** (original). If `-b` is not a cube, no finite family of Möbius branches gives an
odd-parity identity on `y^2 = x^3 + b`. -/
theorem j0_universal_mobius_nogo (hK2 : ringChar K ≠ 2) (hK3 : ringChar K ≠ 3) {b : K}
    (hcube : ∀ x : K, x ^ 3 + b ≠ 0) {m : ℕ} (α β γ δ : Fin m → K)
    (hdet : ∀ i, α i * δ i - β i * γ i ≠ 0) (c : K) (R : RatFunc K)
    (h : ∏ i, (ratMob (α i) (β i) (γ i) (δ i) ^ 3 + RatFunc.C b) = RatFunc.C c * R ^ 2) :
    IsSquare c := by
  have _ := hK2
  exact nogo_finset (three_ne_zero_of_ringChar hK3) hcube α β γ δ hdet Finset.univ c R h
/-- **Theorem 5** (original). (i) A non-affine Möbius map stabilises `x^3 + b` iff `-b` is a
cube. (ii) A 7-branch degree-`≤ 2` odd-parity witness on `y^2 = x^3 + 2` over `𝔽_7`. -/
theorem j0_sharp_2torsion_boundary_and_deg2_witness :
    (∀ {K : Type*} [Field K], ringChar K ≠ 2 → ringChar K ≠ 3 → ∀ b : K, b ≠ 0 →
      ((∃ α β γ δ l : K, γ ≠ 0 ∧ α * δ - β * γ ≠ 0 ∧ l ≠ 0 ∧
        (C α * X + C β) ^ 3 + C b * (C γ * X + C δ) ^ 3 = C l * (X ^ 3 + C b)) ↔
        ∃ r : K, r ^ 3 = -b)) ∧
    (∀ x : ZMod 7, x ^ 3 + 2 ≠ 0) ∧ ¬ IsSquare (6 : ZMod 7) ∧
    (X * ((3 * X ^ 2 + X + 4) ^ 3 + 2 * X ^ 3)) * ((3 * X ^ 2 + 2 * X + 1) ^ 3 + 2) *
      (X * ((3 * X + 4) ^ 3 + 2 * X ^ 3)) * (X * ((X ^ 2 + 2 * X + 6) ^ 3 + 2 * X ^ 3)) *
      (X * ((3 * X + 3) ^ 3 + 2 * X ^ 3)) * ((3 * X ^ 2 + 5 * X + 1) ^ 3 + 2) *
      ((X ^ 2 + 2) ^ 3 + 2) = (C 6 : (ZMod 7)[X]) * (X ^ 20 + 2 * X ^ 18 + 3 * X ^ 16 +
        3 * X ^ 14 + 4 * X ^ 12 + 5 * X ^ 10 + 2 * X ^ 8 + 5 * X ^ 6 + 6 * X ^ 2) ^ 2 := by
  exact ⟨fun hK2 hK3 b hb => stab_iff_cube (three_ne_zero_of_ringChar hK3) hb, witness_F7⟩
/-- **Theorem 6** (original). (i) `j = 1728`: no odd-parity identity from `m ≤ 4` Möbius
branches when `-a` is a nonsquare and `-1` a square. (ii) A 6-branch witness over `𝔽_5`. -/
theorem j1728_4mobius_nogo_and_6mobius_separation :
    (∀ {K : Type*} [Field K], ringChar K ≠ 2 → ∀ a : K, a ≠ 0 → ¬ IsSquare (-a) →
      IsSquare (-1 : K) → ∀ {m : ℕ}, m ≤ 4 → ∀ α β γ δ : Fin m → K,
      (∀ i, α i * δ i - β i * γ i ≠ 0) → ∀ (c : K) (R : RatFunc K),
      ∏ i, (ratMob (α i) (β i) (γ i) (δ i) ^ 3 + RatFunc.C a * ratMob (α i) (β i) (γ i) (δ i)) =
        RatFunc.C c * R ^ 2 → IsSquare c) ∧
    ¬ IsSquare (-2 : ZMod 5) ∧ IsSquare (-1 : ZMod 5) ∧ ¬ IsSquare (3 : ZMod 5) ∧
    (X * 1 * (X ^ 2 + 2)) * ((X + 1) * (X + 3) * ((X + 3) ^ 2 + 2 * (X + 1) ^ 2)) *
      (X * (2 * X + 4) * ((2 * X + 4) ^ 2 + 2 * X ^ 2)) *
      ((X + 1) * (2 * X + 3) * ((2 * X + 3) ^ 2 + 2 * (X + 1) ^ 2)) *
      (1 * (2 * X + 3) * ((2 * X + 3) ^ 2 + 2)) *
      ((X + 2) * (X + 3) * ((X + 3) ^ 2 + 2 * (X + 2) ^ 2)) = (C 3 : (ZMod 5)[X]) *
      (X ^ 11 + 4 * X ^ 10 + 4 * X ^ 7 + 3 * X ^ 5 + X ^ 2 + 2 * X) ^ 2 := by
  exact ⟨fun {K} [Field K] hK2 a ha hna hneg1 {m} hm α β γ δ hΔ c R h => nogo_j1728 hK2 ha hna hneg1 hm α β γ δ hΔ c R h, witness_F5⟩
/-- **Theorem 7** (original). The closed-form CM 3-isogeny `ψ` and its dual `ψ̂`. -/
theorem universal_cm_3isogeny_j0 [DecidableEq K] (hK : ringChar K ∉ ({2, 3, 5, 11, 23} : Finset ℕ))
    {b x0 : K} (hb : b ≠ 0) (hx0 : x0 ^ 3 = -4 * b) :
    let E := swc (-30 * x0 ^ 2) (253 * b)
    E.Δ = -16 * 243 * b ^ 2 ∧ E.Δ ≠ 0 ∧ E.c₄ ^ 3 = -12288000 * E.Δ ∧ E.c₄ ≠ 0 ∧ E.c₆ ≠ 0 ∧
    (∀ x y : K, y ^ 2 = wg 0 b x → x ≠ x0 → isoY x0 x y ^ 2 = wg (-30 * x0 ^ 2) (253 * b) (isoX x0 x)) ∧
    (∀ x y : K, y ^ 2 = wg (-30 * x0 ^ 2) (253 * b) x → x ≠ -3 * x0 → dualY x0 x y ^ 2 = wg 0 b (dualX x0 x)) ∧
    (∀ x y h, x ≠ x0 → ∃ h', isoPt b x0 (.some x y h) = .some (isoX x0 x) (isoY x0 x y) h') ∧
    (∀ x y h, x ≠ -3 * x0 → ∃ h', dualPt b x0 (.some x y h) = .some (dualX x0 x) (dualY x0 x y) h') ∧
    (∀ P, isoPt b x0 P = 0 ↔ P = 0 ∨ ∃ y h, P = .some x0 y h) ∧
    (∀ Q, dualPt b x0 Q = 0 ↔ Q = 0 ∨ ∃ y h, Q = .some (-3 * x0) y h) ∧
    (∀ P Q, isoPt b x0 (P + Q) = isoPt b x0 P + isoPt b x0 Q) ∧
    (∀ P Q, dualPt b x0 (P + Q) = dualPt b x0 P + dualPt b x0 Q) ∧
    (∀ P, dualPt b x0 (isoPt b x0 P) = 3 • P) ∧ ∀ Q, isoPt b x0 (dualPt b x0 Q) = 3 • Q := by
  exact iso7_proof hK hb hx0
/-- **Theorem 8** (original). Isogeny transport of injective, explicitly invertible encodings. -/
theorem universal_odd_isogeny_transport_bijection {G' G S : Type*} [AddCommGroup G']
    [AddCommGroup G] [Finite G'] [Finite G] {N d dinv : ℕ} (hG' : Nat.card G' = N)
    (hG : Nat.card G = N) (φ : G' →+ G) (φh : G →+ G') (h1 : ∀ x, φh (φ x) = d • x)
    (h2 : ∀ y, φ (φh y) = d • y) (hcop : Nat.Coprime d N) (hinv : d * dinv ≡ 1 [MOD N]) :
    Function.Bijective φ ∧ (∀ y, φ (φh (dinv • y)) = y) ∧ (∀ x, φh (dinv • φ x) = x) ∧
    ∀ (T : Set S) (ι' : S → G') (dec' : G' → Option S), IsInvEncoding T ι' dec' →
      IsInvEncoding T (φ ∘ ι') (fun y => dec' (φh (dinv • y))) ∧ ((φ ∘ ι') '' T).ncard = T.ncard := by
  have _ := hcop
  exact transport_proof hG' hG φ φh h1 h2 hinv
/-- **Theorem 9** (original). Arithmetic of `secp256k1`, Pallas, Vesta, BLS12-381, and certified
`j = 0` encodings (conditional on `p` prime and `#E(𝔽_p) = r`, which are not proved here). -/
theorem secp256k1_pallas_vesta_bls12381_encodings :
    (Nat.Coprime 3 secpR ∧ secpX0 ^ 3 % secpP = secpP - 28 ∧ (secpA + 30 * secpX0 ^ 2) % secpP = 0 ∧
      253 * 7 = 1771 ∧ (secpP - 7) ^ ((secpP - 1) / 3) % secpP ≠ 1 ∧ 23 < secpP) ∧
    (Nat.Coprime 3 pallasR ∧ pallasX0 ^ 3 % pallasP = pallasP - 20 ∧
      (pallasA + 30 * pallasX0 ^ 2) % pallasP = 0 ∧ 253 * 5 = 1265 ∧
      (pallasP - 5) ^ ((pallasP - 1) / 3) % pallasP ≠ 1 ∧ 23 < pallasP) ∧
    (Nat.Coprime 3 pallasP ∧ vestaX0 ^ 3 % pallasR = pallasR - 20 ∧
      (vestaA + 30 * vestaX0 ^ 2) % pallasR = 0 ∧ (pallasR - 5) ^ ((pallasR - 1) / 3) % pallasR ≠ 1) ∧
    (Nat.Coprime 11 blsR ∧ 11 ∣ blsH ∧ (blsP - 16) ^ ((blsP - 1) / 3) % blsP ≠ 1 ∧
      blsA % blsP ≠ 0 ∧ blsB % blsP ≠ 0 ∧ (4 * blsA ^ 3 + 27 * blsB ^ 2) % blsP ≠ 0) ∧
    (∀ [Fact secpP.Prime], Nat.card (swc (0 : ZMod secpP) 7).Point = secpR →
      J0Certified secpP secpR 7 secpX0
        0xaa43a78c26fbf97e023de81405700401faa5b203ce958c2daabb80ea0b9042c7 0x152d108e9f2208f4358371c85051f0d0f8714676992504c9c01c17eab36c1711
        0x86f360c0d26c4f662218fe3289b692dcb0c6b339160d2d34acb6003e6426717e 3) ∧
    (∀ [Fact pallasP.Prime], Nat.card (swc (0 : ZMod pallasP) 5).Point = pallasR →
      J0Certified pallasP pallasR 5 pallasX0
        0x22f1fd228f2d8646e01dc1ec9f6b97ee021aa088d1a3da3a447809cff8a732d6 0x811c364e5a384341894b9d0c81257c0e7c066c808b7e1dfdb93c3ae7728ab19
        0x2bbde48b80bbecd853a7c01d2130522c06b5f2f78a38545cbb6f880d3b54aaf1 5) ∧
    (∀ [Fact pallasR.Prime], Nat.card (swc (0 : ZMod pallasR) 5).Point = pallasP →
      J0Certified pallasR pallasP 5 vestaX0
        0xd8236e5352dd2fd28c03a0bb6eee6eb125d8e26566e6e8bcfacbfc03cae381e 0x19ae2f7b038b9c782c2710f2657b1c8e93dbdbe5b0547e64079f4cec8007a951
        0x351998f26f912ebe387e1b9b5178ab2cca2971aa4672cf22fd169fd15da401ab 5) := by
  obtain ⟨a1, a2, a3, a4⟩ := curve_arith
  exact ⟨a1, a2, a3, a4, fun h => secp_cert h, fun h => pallas_cert h, fun h => vesta_cert h⟩

end ElligatorPrimeJ0
