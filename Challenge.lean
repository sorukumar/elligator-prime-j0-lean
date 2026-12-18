/-
Copyright 2026 Saurabh Kumar.
Licensed under the Apache License, Version 2.0 (http://www.apache.org/licenses/LICENSE-2.0).
-/
module

public import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Point
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.FieldTheory.RatFunc.AsPolynomial
public import Mathlib.NumberTheory.LegendreSymbol.QuadraticChar.Basic
public import Mathlib.RingTheory.AdjoinRoot

/-!
# Elligator Prime Formalization and Isogeny Transport (`secp256k1`, Pallas, Vesta)

Theorems 1–3 formalize Fadavi–Jao, *Elligator Prime* (IACR ePrint 2026/3058): Thm 6 & Prop 7,
Lemmas 8–9 & Thm 10, Lemmas 11–12 & Thm 13. Theorems 4–9 establish `K(X)` Möbius obstructions
at `j = 0` and `j = 1728` (plus `𝔽_7`/`𝔽_5` polynomial witnesses), a generic closed-form
3-isogeny under `x0^3 = -4 b` (extending the RFC 9380 §8.7 / Appendix E.1 secp256k1
3-isogeny precedent), odd-degree isogeny transport, and conditional `secp256k1`/Pallas/Vesta
encodings (assuming `p` prime and `#E(𝔽_p) = r`) plus BLS12-381 arithmetic facts.
-/

@[expose] public section

namespace ElligatorPrimeJ0
open Polynomial
variable {K : Type*} [Field K]

/-- The cubic `g(x) = x^3 + a x + b`. -/
def wg (a b x : K) : K := x ^ 3 + a * x + b
/-- The cubic `X^3 + a X + b` as a polynomial. -/
noncomputable def gpoly (a b : K) : K[X] := X ^ 3 + C a * X + C b
/-- The short Weierstrass curve `y^2 = x^3 + a x + b`. -/
def swc (a b : K) : WeierstrassCurve.Affine K := ⟨0, 0, 0, a, b⟩
/-- Möbius map `x ↦ (α x + β) / (γ x + η)` (Lean's `x / 0 = 0` convention at the pole). -/
def mob (α β γ η x : K) : K := (α * x + β) / (γ * x + η)
/-- `(γ X + η)^3 g((α X + β)/(γ X + η))`, homogenised as a polynomial. -/
noncomputable def mobCubic (a b α β γ η : K) : K[X] :=
  (C α * X + C β) ^ 3 + C a * (C α * X + C β) * (C γ * X + C η) ^ 2 + C b * (C γ * X + C η) ^ 3
/-- Product of the four Legendre symbols `χ(g(x_i))`. -/
def fourProd [Fintype K] [DecidableEq K] (a b x1 x2 x3 x4 : K) : ℤ :=
  quadraticChar K (wg a b x1) * quadraticChar K (wg a b x2) * quadraticChar K (wg a b x3) * quadraticChar K (wg a b x4)
/-- The square root of `z` whose sign bit `sgn` equals `s` (junk `0` if there is none). -/
noncomputable def sqrtSel (sgn : K → Bool) (s : Bool) (z : K) : K :=
  open Classical in if h : ∃ y : K, y ^ 2 = z ∧ sgn y = s then h.choose else 0
/-- Four-branch selection rule: the valid abscissa of the odd pair, sign bit `0` for pair A
`(x1, x2)` and `1` for pair B `(x3, x4)`. -/
noncomputable def fbSel [Fintype K] [DecidableEq K] (a b : K) (sgn : K → Bool)
    (x1 x2 x3 x4 : K) : K × K :=
  if quadraticChar K (wg a b x1) * quadraticChar K (wg a b x2) = -1 then
    let x := if quadraticChar K (wg a b x1) = 1 then x1 else x2
    (x, sqrtSel sgn false (wg a b x))
  else
    let x := if quadraticChar K (wg a b x3) = 1 then x3 else x4
    (x, sqrtSel sgn true (wg a b x))
/-- The four-branch encoding `e(t)` of ePrint 2026/3058, Theorem 6. -/
noncomputable def fourBranchEnc {ι : Type*} [Fintype K] [DecidableEq K] (a b : K)
    (sgn : K → Bool) (σ : ι → ι) (XA XB : ι → K) (t : ι) : K × K :=
  fbSel a b sgn (XA t) (XA (σ t)) (XB t) (XB (σ t))
/-- The decoder of Proposition 7: sign bit, inverse of the selected branch, orbit
representative, then a re-encoding check. -/
noncomputable def fourBranchDec {ι : Type*} (enc : ι → K × K) (sgn : K → Bool) (B : Set ι)
    (XAinv XBinv : K → ι) (rep : ι → ι) (P : K × K) : Option ι :=
  open Classical in
  let t := rep (if sgn P.2 then XBinv P.1 else XAinv P.1)
  if t ∈ B ∧ enc t = P then some t else none
/-- `enc` is injective on `S` and `dec` is an exact left inverse on `S` rejecting everything else. -/
def IsInvEncoding {α β : Type*} (S : Set α) (enc : α → β) (dec : β → Option α) : Prop :=
  Set.InjOn enc S ∧ (∀ t ∈ S, dec (enc t) = some t) ∧ ∀ P t, dec P = some t → t ∈ S ∧ enc t = P
/-- The branch `X_p(t) = w + (t - D)/(t - 1)`. -/
def epX (w D t : K) : K := w + (t - D) / (t - 1)
/-- Elligator Prime encoding on the parameter `t` (a square): `t = 1 ↦ O`; `t = 0` uses the orbit
`{0, ∞}`; a root of `g` among the pair-A branches gives the 2-torsion point `(θ, 0)`. -/
noncomputable def epEnc [Fintype K] [DecidableEq K] (a b α β γ η D : K) (sgn : K → Bool)
    (t : K) : Option (K × K) :=
  let w := -η / γ
  let x1 := if t = 0 then w + D else epX w D t
  let x2 := if t = 0 then w + 1 else epX w D (D / t)
  if t = 1 then none else if wg a b x1 = 0 then some (x1, 0) else if wg a b x2 = 0 then
    some (x2, 0) else some (fbSel a b sgn x1 x2 (mob α β γ η x1) (mob α β γ η x2))
/-- Explicit decoder for `epEnc`: undo `ρ` if the sign bit is `1`, invert `X_p`, take the square
representative of the orbit `{t, D/t}`, and re-encode to check. -/
noncomputable def epDec [Fintype K] [DecidableEq K] (a b α β γ η D : K) (sgn : K → Bool) :
    Option (K × K) → Option K
  | none => some 1
  | some P =>
    open Classical in
    let w := -η / γ
    let z := if P.2 ≠ 0 ∧ sgn P.2 = true then (η * P.1 - β) / (α - γ * P.1) else P.1
    let t := (z - w - D) / (z - w - 1)
    let s := if IsSquare t then t else D / t
    if epEnc a b α β γ η D sgn s = some P then some s else none
/-- Affine coordinates to a point of `E(K)` (`none ↦ O`). -/
noncomputable def toPoint (a b : K) : Option (K × K) → (swc a b).Point
  | none => 0
  | some P => open Classical in if h : (swc a b).Nonsingular P.1 P.2 then .some _ _ h else 0
/-- A point of `E(K)` to affine coordinates (`O ↦ none`). -/
def ofPoint {a b : K} : (swc a b).Point → Option (K × K)
  | .zero => none
  | .some x y _ => some (x, y)
/-- Elligator Prime encoding into `E(K)`, and its decoder on points. -/
noncomputable def epPt [Fintype K] [DecidableEq K] (a b α β γ η D : K) (sgn : K → Bool) (t : K) :
    (swc a b).Point := toPoint a b (epEnc a b α β γ η D sgn t)
/-- Decoder of `epPt` on points. -/
noncomputable def epDecPt [Fintype K] [DecidableEq K] (a b α β γ η D : K) (sgn : K → Bool)
    (P : (swc a b).Point) : Option K :=
  epDec a b α β γ η D sgn (ofPoint P)
/-- The Möbius rational function `(α X + β)/(γ X + δ) ∈ K(X)`. -/
noncomputable def ratMob (α β γ δ : K) : RatFunc K :=
  (RatFunc.C α * RatFunc.X + RatFunc.C β) / (RatFunc.C γ * RatFunc.X + RatFunc.C δ)
/-- Vélu 3-isogeny `ψ : y^2 = x^3 + b → y^2 = x^3 - 30 x0^2 x + 253 b` (kernel `x = x0`) and its
dual `ψ̂` (kernel `x = -3 x0`), in coordinates. -/
def isoX (x0 x : K) : K := (x ^ 3 - 2 * x0 * x ^ 2 + 7 * x0 ^ 2 * x - 3 * x0 ^ 3) / (x - x0) ^ 2
def isoY (x0 x y : K) : K := y * ((x - x0) ^ 3 - 6 * x0 ^ 2 * x) / (x - x0) ^ 3
def dualX (x0 x : K) : K :=
  (x ^ 3 + 6 * x0 * x ^ 2 + 3 * x0 ^ 2 * x - 19 * x0 ^ 3) / (9 * (x + 3 * x0) ^ 2)
def dualY (x0 x y : K) : K :=
  y * (x ^ 3 + 9 * x0 * x ^ 2 + 33 * x0 ^ 2 * x + 47 * x0 ^ 3) / (27 * (x + 3 * x0) ^ 3)
/-- `ψ` on points. -/
noncomputable def isoPt (b x0 : K) : (swc 0 b).Point → (swc (-30 * x0 ^ 2) (253 * b)).Point
  | .zero => 0
  | .some x y _ => open Classical in
    if h : x ≠ x0 ∧ (swc (-30 * x0 ^ 2) (253 * b)).Nonsingular (isoX x0 x) (isoY x0 x y) then
      .some _ _ h.2 else 0
/-- `ψ̂` on points. -/
noncomputable def dualPt (b x0 : K) : (swc (-30 * x0 ^ 2) (253 * b)).Point → (swc 0 b).Point
  | .zero => 0
  | .some x y _ => open Classical in
    if h : x ≠ -3 * x0 ∧ (swc 0 b).Nonsingular (dualX x0 x) (dualY x0 x y) then
      .some _ _ h.2 else 0
/-- The certified `j = 0` encoding: Elligator Prime (Case I) on `E'` followed by `ψ̂`, with
decoder `P ↦ epDec(ψ(k • P))`, `k = 3⁻¹ mod r`. -/
def J0Certified (p r : ℕ) [Fact p.Prime] (b x0 α β η D : ZMod p) : Prop :=
  ¬ IsSquare D ∧ ∀ sgn : ZMod p → Bool, (∀ y, y ≠ 0 → sgn (-y) = !sgn y) →
    IsInvEncoding {t | IsSquare t} (fun t => dualPt b x0 (epPt (-30 * x0 ^ 2) (253 * b) α β 1 η D sgn t))
      (fun P => epDecPt (-30 * x0 ^ 2) (253 * b) α β 1 η D sgn (isoPt b x0 (((2 * r + 1) / 3) • P))) ∧
    ((fun t => dualPt b x0 (epPt (-30 * x0 ^ 2) (253 * b) α β 1 η D sgn t)) '' {t | IsSquare t}).ncard = (p + 1) / 2
/-! Curve constants. -/
def secpP : ℕ := 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEFFFFFC2F
def secpR : ℕ := 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEBAAEDCE6AF48A03BBFD25E8CD0364141
def secpX0 : ℕ := 0x7cf24bd3b5eb4f5a53f61dce2f38b063567891e6053a6049f631b90fdc6cbb93
def secpA : ℕ := 0x3f8731abdd661adca08a5558f0f5d272e953d363cb6f0e5d405447c01a444533
def pallasP : ℕ := 0x40000000000000000000000000000000224698fc094cf91b992d30ed00000001
def pallasR : ℕ := 0x40000000000000000000000000000000224698fc0994a8dd8c46eb2100000001
def pallasX0 : ℕ := 0xf8e87bfa4ac44d539babff77ab6e1bef516fb4a4dc965c4ba47649b3c1f7930
def pallasA : ℕ := 0x18354a2eb0ea8c9c49be2d7258370742b74134581a27a59f92bb4b0b657a014b
def vestaX0 : ℕ := 0xf9e82daa1028e002af68eeb31bab6ceb5cd78113e9f089970b0dd9737cdd0f1
def vestaA : ℕ := 0xd0a8e710aa2d568847532d7307155ab994cfab50768d24e8a96fba48016fbf2
def blsP : ℕ := 0x1a0111ea397fe69a4b1ba7b6434bacd764774b84f38512bf6730d2a0f6b0f6241eabfffeb153ffffb9feffffffffaaab
def blsR : ℕ := 0x73eda753299d7d483339d80809a1d80553bda402fffe5bfeffffffff00000001
def blsH : ℕ := 0x396c8c005555e1568c00aaab0000aaab
def blsA : ℕ := 0x144698a3b8e9433d693a02c96d4982b0ea985383ee66a8d8e8981aefd881ac98936f8da0e0f97f5cf428082d584c1d
def blsB : ℕ := 0x12e2908d11688030018b12e8753eee3b2016c1f0f24f4070a0b9c14fcef35ef55a23215a316ceaa5d1cc48e98e172be0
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
  sorry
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
  sorry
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
  sorry
/-- **Theorem 4.** If `-b` is not a cube, no finite family of Möbius branches gives an
odd-parity rational-function identity in `K(X)` on `y^2 = x^3 + b`. -/
theorem j0_universal_mobius_nogo (hK2 : ringChar K ≠ 2) (hK3 : ringChar K ≠ 3) {b : K}
    (hcube : ∀ x : K, x ^ 3 + b ≠ 0) {m : ℕ} (α β γ δ : Fin m → K)
    (hdet : ∀ i, α i * δ i - β i * γ i ≠ 0) (c : K) (R : RatFunc K)
    (h : ∏ i, (ratMob (α i) (β i) (γ i) (δ i) ^ 3 + RatFunc.C b) = RatFunc.C c * R ^ 2) :
    IsSquare c := by
  sorry
/-- **Theorem 5.** (i) A non-affine Möbius map stabilises `x^3 + b` iff `-b` is a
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
  sorry
/-- **Theorem 6.** (i) `j = 1728`: no `K(X)` rational-function odd-parity identity from `m ≤ 4`
Möbius branches when `-a` is a nonsquare and `-1` a square (pointwise constructions left open).
(ii) One 6-branch polynomial witness over `𝔽_5` (without a controlled-fibre encoding). -/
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
  sorry
/-- **Theorem 7.** Generic closed-form CM 3-isogeny `ψ` (`x0^3 = -4b`) and its dual `ψ̂`. -/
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
  sorry
/-- **Theorem 8.** Isogeny transport of injective, explicitly invertible encodings. -/
theorem universal_odd_isogeny_transport_bijection {G' G S : Type*} [AddCommGroup G']
    [AddCommGroup G] [Finite G'] [Finite G] {N d dinv : ℕ} (hG' : Nat.card G' = N)
    (hG : Nat.card G = N) (φ : G' →+ G) (φh : G →+ G') (h1 : ∀ x, φh (φ x) = d • x)
    (h2 : ∀ y, φ (φh y) = d • y) (hcop : Nat.Coprime d N) (hinv : d * dinv ≡ 1 [MOD N]) :
    Function.Bijective φ ∧ (∀ y, φ (φh (dinv • y)) = y) ∧ (∀ x, φh (dinv • φ x) = x) ∧
    ∀ (T : Set S) (ι' : S → G') (dec' : G' → Option S), IsInvEncoding T ι' dec' →
      IsInvEncoding T (φ ∘ ι') (fun y => dec' (φh (dinv • y))) ∧ ((φ ∘ ι') '' T).ncard = T.ncard := by
  sorry
/-- **Theorem 9.** Arithmetic of `secp256k1`, Pallas, Vesta, BLS12-381, and conditional
certified `j = 0` encodings on `secp256k1`, Pallas, and Vesta (assuming `p` prime and `#E(𝔽_p) = r`). -/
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
  sorry

end ElligatorPrimeJ0
