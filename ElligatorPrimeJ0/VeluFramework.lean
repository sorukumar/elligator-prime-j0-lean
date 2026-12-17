/-
Copyright 2026 Saurabh Kumar.
Licensed under the Apache License, Version 2.0 (http://www.apache.org/licenses/LICENSE-2.0).
-/
module

public import ElligatorPrimeJ0.Defs
import Mathlib.Tactic

/-!
# Additivity of point maps from collinear triples

For short Weierstrass curves `W : y^2 = x^3 + a x + b`, `W' : y^2 = x^3 + a' x + b'`, we prove that a
map `F : W(K) → W'(K)` given off a "kernel abscissa" `k` by `(x, y) ↦ (fX x, fY x y)`, with
`fY x (-y) = -fY x y`, is additive as soon as it sends collinear triples to collinear triples:

* `Col a b x₁ x₂ x₃ ℓ ν` says that `x^3 + a x + b - (ℓ x + ν)^2 = (x - x₁)(x - x₂)(x - x₃)`,
  i.e. the three points `(xᵢ, ℓ xᵢ + ν)` are the intersection of `W` with a line, with multiplicity.
* `add_col`: Mathlib's `P + Q` (for `P ≠ -Q`) is `-R` for the third point `R` on the chord/tangent.
* `col_add`: conversely, three nonsingular points cut out by a line sum to zero.
* `additive_of_lines`: if every collinear triple off the kernel maps to a collinear triple, and a
  line through the kernel point maps to a vertical line, then `F (P + Q) = F P + F Q`.
-/

@[expose] public section

namespace ElligatorPrimeJ0

open WeierstrassCurve.Affine WeierstrassCurve.Affine.Point

variable {K : Type*} [Field K]

/-- `x^3 + a x + b - (ℓ x + ν)^2 = (x - x₁)(x - x₂)(x - x₃)` (Vieta form). -/
def Col (a b x1 x2 x3 l n : K) : Prop :=
  x1 + x2 + x3 = l ^ 2 ∧ x1 * x2 + x1 * x3 + x2 * x3 = a - 2 * l * n ∧ x1 * x2 * x3 = n ^ 2 - b

section Col

variable {a b x1 x2 x3 l n : K}

theorem Col.swap (h : Col a b x1 x2 x3 l n) : Col a b x2 x1 x3 l n := by
  obtain ⟨h1, h2, h3⟩ := h
  exact ⟨by linear_combination h1, by linear_combination h2, by linear_combination h3⟩

theorem Col.rot (h : Col a b x1 x2 x3 l n) : Col a b x2 x3 x1 l n := by
  obtain ⟨h1, h2, h3⟩ := h
  exact ⟨by linear_combination h1, by linear_combination h2, by linear_combination h3⟩

theorem Col.onCurve (h : Col a b x1 x2 x3 l n) : (l * x1 + n) ^ 2 = x1 ^ 3 + a * x1 + b := by
  obtain ⟨h1, h2, h3⟩ := h
  linear_combination (-x1 ^ 2) * h1 + x1 * h2 - h3

end Col

theorem swc_negY (a b x y : K) : (swc a b).negY x y = -y := by
  simp [WeierstrassCurve.Affine.negY, swc]

theorem swc_equation {a b x y : K} : (swc a b).Equation x y ↔ y ^ 2 = x ^ 3 + a * x + b := by
  rw [equation_iff']; simp only [swc]
  constructor <;> intro h <;> linear_combination h

theorem swc_nonsingular_iff {a b x y : K} : (swc a b).Nonsingular x y ↔
    y ^ 2 = x ^ 3 + a * x + b ∧ (3 * x ^ 2 + a ≠ 0 ∨ 2 * y ≠ 0) := by
  rw [nonsingular_iff', swc_equation]; simp only [swc]
  constructor
  · rintro ⟨h1, h2 | h2⟩
    · exact ⟨h1, Or.inl fun h => h2 (by linear_combination -h)⟩
    · exact ⟨h1, Or.inr fun h => h2 (by linear_combination h)⟩
  · rintro ⟨h1, h2 | h2⟩
    · exact ⟨h1, Or.inl fun h => h2 (by linear_combination -h)⟩
    · exact ⟨h1, Or.inr fun h => h2 (by linear_combination h)⟩

theorem pt_congr {W : WeierstrassCurve.Affine K} {x y x' y' : K} {h : W.Nonsingular x y}
    {h' : W.Nonsingular x' y'} (hx : x = x') (hy : y = y') :
    (Point.some x y h : W.Point) = Point.some x' y' h' := by
  subst hx hy; rfl

section Bridges

variable [DecidableEq K]

/-- **Bridge 1.** Mathlib's chord-and-tangent sum in terms of a collinear triple. -/
theorem add_col {a b x1 y1 x2 y2 : K} (h1 : (swc a b).Nonsingular x1 y1)
    (h2 : (swc a b).Nonsingular x2 y2) (hxy : ¬(x1 = x2 ∧ y1 = (swc a b).negY x2 y2)) :
    ∃ l n : K, Col a b x1 x2 (l ^ 2 - x1 - x2) l n ∧ y1 = l * x1 + n ∧ y2 = l * x2 + n ∧
      ∃ h3 : (swc a b).Nonsingular (l ^ 2 - x1 - x2) (l * (l ^ 2 - x1 - x2) + n),
        (Point.some _ _ h1 + Point.some _ _ h2 : (swc a b).Point) = -Point.some _ _ h3 := by
  set l := (swc a b).slope x1 x2 y1 y2 with hl
  have e1 := (swc_nonsingular_iff.mp h1).1
  have e2 := (swc_nonsingular_iff.mp h2).1
  -- the second point lies on the line, and the tangency / chord relation
  have key : y2 = l * x2 + (y1 - l * x1) ∧
      x1 ^ 2 + x1 * x2 + x2 ^ 2 + a - l ^ 2 * (x1 + x2) - 2 * l * (y1 - l * x1) = 0 := by
    by_cases hx : x1 = x2
    · subst hx
      have hy : y1 ≠ (swc a b).negY x1 y2 := fun h => hxy ⟨rfl, h⟩
      have hyy := Y_eq_of_Y_ne h1.1 h2.1 rfl hy
      subst hyy
      rw [swc_negY] at hy
      have hy0 : y1 + y1 ≠ 0 := by intro h; apply hy; linear_combination h
      have hs : l = (3 * x1 ^ 2 + a) / (y1 + y1) := by
        rw [hl, slope_of_Y_ne rfl (by rw [swc_negY]; exact hy), swc_negY]
        simp only [swc]; congr 1 <;> ring
      refine ⟨by ring, ?_⟩
      have : l * (y1 + y1) = 3 * x1 ^ 2 + a := by rw [hs, div_mul_cancel₀ _ hy0]
      linear_combination -this
    · have hx' : x1 - x2 ≠ 0 := sub_ne_zero.mpr hx
      have hs : l = (y1 - y2) / (x1 - x2) := by rw [hl, slope_of_X_ne hx]
      have hy2 : y2 = l * x2 + (y1 - l * x1) := by rw [hs]; field_simp; ring
      refine ⟨hy2, ?_⟩
      have hq : (x1 - x2) * (x1 ^ 2 + x1 * x2 + x2 ^ 2 + a - l ^ 2 * (x1 + x2) -
          2 * l * (y1 - l * x1)) = 0 := by
        have c2 : x2 ^ 3 + a * x2 + b - (l * x2 + (y1 - l * x1)) ^ 2 = 0 := by
          rw [← hy2]; linear_combination -e2
        linear_combination -e1 - c2
      exact (mul_eq_zero.mp hq).resolve_left hx'
  obtain ⟨hy2, hq⟩ := key
  set n := y1 - l * x1 with hn
  have hcol : Col a b x1 x2 (l ^ 2 - x1 - x2) l n := by
    have c2 : x1 * x2 + x1 * (l ^ 2 - x1 - x2) + x2 * (l ^ 2 - x1 - x2) = a - 2 * l * n := by
      linear_combination -hq
    refine ⟨by ring, c2, ?_⟩
    have c1 : x1 ^ 3 + a * x1 + b - (l * x1 + n) ^ 2 = 0 := by
      rw [hn]; linear_combination -e1
    linear_combination c1 + x1 * c2
  have h3 := nonsingular_negAdd h1 h2 hxy
  have eX : (swc a b).addX x1 x2 l = l ^ 2 - x1 - x2 := by simp [swc]
  have eY : (swc a b).negAddY x1 x2 y1 l = l * (l ^ 2 - x1 - x2) + n := by
    simp only [negAddY, eX, hn]; ring
  rw [← hl, eX, eY] at h3
  refine ⟨l, n, hcol, by rw [hn]; ring, hy2, h3, ?_⟩
  rw [add_some hxy, neg_some]
  apply pt_congr
  · rw [← hl, eX]
  · rw [← hl, addY, eX, eY]

/-- **Bridge 2.** Three nonsingular points cut out by a line sum to zero. -/
theorem col_add (hK2 : (2 : K) ≠ 0) {a b X1 X2 X3 L N : K} (hc : Col a b X1 X2 X3 L N)
    (h1 : (swc a b).Nonsingular X1 (L * X1 + N)) (h2 : (swc a b).Nonsingular X2 (L * X2 + N))
    (h3 : (swc a b).Nonsingular X3 (L * X3 + N)) :
    (Point.some _ _ h1 + Point.some _ _ h2 : (swc a b).Point) = -Point.some _ _ h3 := by
  have hX3 : X3 = L ^ 2 - X1 - X2 := by linear_combination hc.1
  by_cases hx : X1 = X2
  · subst hx
    have htan : 3 * X1 ^ 2 + a - 2 * L * (L * X1 + N) = 0 := by
      linear_combination 2 * X1 * hc.1 - hc.2.1
    have hy : L * X1 + N ≠ (swc a b).negY X1 (L * X1 + N) := by
      rw [swc_negY]; intro h
      have hy0 : L * X1 + N = 0 := by
        have : (2 : K) * (L * X1 + N) = 0 := by linear_combination h
        exact (mul_eq_zero.mp this).resolve_left hK2
      rcases (swc_nonsingular_iff.mp h1).2 with h | h
      · apply h; rw [hy0] at htan; linear_combination htan
      · apply h; rw [hy0]; ring
    rw [add_of_Y_ne hy, neg_some]
    have hy' : L * X1 + N - -(L * X1 + N) ≠ 0 := by
      intro h; apply hy; rw [swc_negY]; linear_combination h
    have hs : (swc a b).slope X1 X1 (L * X1 + N) (L * X1 + N) = L := by
      rw [slope_of_Y_ne rfl hy, swc_negY, div_eq_iff hy']; simp only [swc]
      linear_combination htan
    apply pt_congr
    · rw [hs]; simp only [addX, swc]; linear_combination -hX3
    · rw [hs, addY, swc_negY, swc_negY]; simp only [negAddY, addX, swc]
      rw [hX3]; ring
  · rw [add_of_X_ne hx, neg_some]
    have hs : (swc a b).slope X1 X2 (L * X1 + N) (L * X2 + N) = L := by
      rw [slope_of_X_ne hx]; field_simp [sub_ne_zero.mpr hx]; ring
    apply pt_congr
    · rw [hs]; simp only [addX, swc]; linear_combination -hX3
    · rw [hs, addY, swc_negY, swc_negY]; simp only [negAddY, addX, swc]
      rw [hX3]; ring

end Bridges

section Additive

variable [DecidableEq K]

/-- **Additivity from lines.** -/
theorem additive_of_lines (hK2 : (2 : K) ≠ 0) {a b a' b' k : K} (fX : K → K) (fY : K → K → K)
    (F : (swc a b).Point → (swc a' b').Point) (hF0 : F 0 = 0)
    (hFk : ∀ y h, F (.some k y h) = 0)
    (hFs : ∀ x y h, x ≠ k → ∃ h', F (.some x y h) = .some (fX x) (fY x y) h')
    (_hns : ∀ X Y : K, Y ^ 2 = X ^ 3 + a' * X + b' → (swc a' b').Nonsingular X Y)
    (hneg : ∀ x y, fY x (-y) = -fY x y)
    (hline : ∀ x1 x2 x3 l n, Col a b x1 x2 x3 l n → x1 ≠ k → x2 ≠ k → x3 ≠ k →
      ∃ L N, Col a' b' (fX x1) (fX x2) (fX x3) L N ∧ fY x1 (l * x1 + n) = L * fX x1 + N ∧
        fY x2 (l * x2 + n) = L * fX x2 + N ∧ fY x3 (l * x3 + n) = L * fX x3 + N)
    (hker : ∀ x2 x3 l n, Col a b k x2 x3 l n → x2 ≠ k →
      x3 ≠ k ∧ fX x2 = fX x3 ∧ fY x2 (l * x2 + n) = -fY x3 (l * x3 + n)) :
    ∀ P Q, F (P + Q) = F P + F Q := by
  -- `F` commutes with negation
  have hFneg : ∀ P, F (-P) = -F P := by
    rintro (_ | ⟨x, y, h⟩)
    · show F (-0) = -F 0; simp [hF0]
    · rw [neg_some]
      by_cases hx : x = k
      · subst hx; rw [hFk, hFk, Point.neg_zero]
      · obtain ⟨h', e⟩ := hFs x y h hx
        obtain ⟨h'', e'⟩ := hFs x _ ((nonsingular_neg ..).mpr h) hx
        rw [e, e', neg_some]
        exact pt_congr rfl (by rw [swc_negY, swc_negY, hneg])
  -- images of points in the kernel / off the kernel
  have hval : ∀ x y h, x ≠ k → ∀ L N, fY x y = L * fX x + N →
      ∃ h', F (.some x y h) = .some (fX x) (L * fX x + N) h' := by
    intro x y h hx L N e
    obtain ⟨h', e'⟩ := hFs x y h hx
    exact ⟨e ▸ h', by rw [e']; exact pt_congr rfl e⟩
  have hFk' : ∀ x y h, x = k → F (.some x y h) = 0 := by
    intro x y h hx; subst hx; exact hFk y h
  rintro (_ | ⟨x1, y1, h1⟩) (_ | ⟨x2, y2, h2⟩)
  · show F (0 + 0) = F 0 + F 0; simp [hF0]
  · show F (0 + _) = F 0 + _; rw [hF0, zero_add, zero_add]
  · show F (_ + 0) = _ + F 0; rw [hF0, add_zero, add_zero]
  by_cases hxy : x1 = x2 ∧ y1 = (swc a b).negY x2 y2
  · rw [add_of_Y_eq hxy.1 hxy.2, hF0]
    have : (Point.some x2 y2 h2 : (swc a b).Point) = -Point.some x1 y1 h1 := by
      rw [neg_some]; exact pt_congr hxy.1.symm (by rw [hxy.2, swc_negY, swc_negY, neg_neg])
    rw [this, hFneg, add_neg_cancel]
  obtain ⟨l, n, hc, hy1, hy2, h3, hsum⟩ := add_col h1 h2 hxy
  rw [hsum, hFneg]
  subst hy1 hy2
  set x3 := l ^ 2 - x1 - x2
  rw [neg_eq_iff_eq_neg, neg_add]
  by_cases hk1 : x1 = k
  · rw [hFk' _ _ h1 hk1, Point.neg_zero, zero_add]
    have hc1 : Col a b k x2 x3 l n := by rw [← hk1]; exact hc
    by_cases hk2 : x2 = k
    · have hk3 : x3 = k := by
        by_contra hk3
        have hc3 : Col a b k x3 x2 l n := hc1.rot.rot.swap
        exact (hker _ _ _ _ hc3 hk3).1 hk2
      rw [hFk' _ _ h2 hk2, hFk' _ _ h3 hk3, Point.neg_zero]
    · obtain ⟨hk3, eX, eY⟩ := hker _ _ _ _ hc1 hk2
      obtain ⟨h2', e2⟩ := hFs _ _ h2 hk2
      obtain ⟨h3', e3⟩ := hFs _ _ h3 hk3
      rw [e2, e3, neg_some]
      exact pt_congr eX.symm (by rw [swc_negY, eY, neg_neg])
  by_cases hk2 : x2 = k
  · have hc2 : Col a b k x1 x3 l n := by rw [← hk2]; exact hc.swap
    obtain ⟨hk3, eX, eY⟩ := hker _ _ _ _ hc2 hk1
    obtain ⟨h1', e1⟩ := hFs _ _ h1 hk1
    obtain ⟨h3', e3⟩ := hFs _ _ h3 hk3
    rw [hFk' _ _ h2 hk2, e1, e3, Point.neg_zero, add_zero, neg_some]
    exact pt_congr eX.symm (by rw [swc_negY, eY, neg_neg])
  by_cases hk3 : x3 = k
  · have hc' : Col a b k x1 x2 l n := by rw [← hk3]; exact hc.rot.rot
    obtain ⟨-, eX, eY⟩ := hker _ _ _ _ hc' hk1
    obtain ⟨h1', e1⟩ := hFs _ _ h1 hk1
    obtain ⟨h2', e2⟩ := hFs _ _ h2 hk2
    have hQ : (Point.some _ _ h2' : (swc a' b').Point) = -Point.some _ _ h1' := by
      rw [neg_some]; exact pt_congr eX.symm (by rw [swc_negY, eY, neg_neg])
    rw [hFk' _ _ h3 hk3, e1, e2, hQ, neg_neg, neg_add_cancel]
  obtain ⟨L, N, hc', e1, e2, e3⟩ := hline _ _ _ _ _ hc hk1 hk2 hk3
  obtain ⟨q1, f1⟩ := hval _ _ h1 hk1 L N e1
  obtain ⟨q2, f2⟩ := hval _ _ h2 hk2 L N e2
  obtain ⟨q3, f3⟩ := hval _ _ h3 hk3 L N e3
  rw [f1, f2, f3, ← neg_add, col_add hK2 hc' q1 q2 q3, neg_neg]

end Additive

end ElligatorPrimeJ0
