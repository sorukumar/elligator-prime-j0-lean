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
# Core definitions for Elligator Prime and the `j = 0` gap

Exact mirror of all definitions in `Challenge.lean`.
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
end ElligatorPrimeJ0
