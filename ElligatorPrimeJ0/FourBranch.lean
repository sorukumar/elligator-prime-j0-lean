/-
Copyright 2026 Saurabh Kumar.
Licensed under the Apache License, Version 2.0 (http://www.apache.org/licenses/LICENSE-2.0).
-/
module

public import ElligatorPrimeJ0.Defs
import Mathlib.Tactic

/-!
# The four-branch principle (Theorem 1)

Formalizes ePrint 2026/3058, Theorem 6 and Proposition 7: the selection rule `fbSel` picks the
valid abscissa of the odd pair, lands on the curve, is symmetric within each pair, and its sign
bit identifies the pair. Consequently the four-branch encoding has fibres `{t, σ t}`, is injective
on any transversal of the `σ`-orbits, and the sign-bit decoder inverts it exactly.
-/

@[expose] public section

namespace ElligatorPrimeJ0

variable {K : Type*} [Field K]

/-- A nonzero element has Legendre symbol `±1`. -/
theorem qc_dichotomy [Fintype K] [DecidableEq K] {z : K} (hz : z ≠ 0) :
    quadraticChar K z = 1 ∨ quadraticChar K z = -1 :=
  quadraticChar_dichotomy hz

/-- The sign-selected square root of a nonzero square. -/
theorem sqrtSel_spec (sgn : K → Bool) (hsgn : ∀ y : K, y ≠ 0 → sgn (-y) = !sgn y) (s : Bool)
    {z : K} (hz : z ≠ 0) (hsq : IsSquare z) :
    sqrtSel sgn s z ^ 2 = z ∧ sgn (sqrtSel sgn s z) = s ∧ sqrtSel sgn s z ≠ 0 := by
  have hex : ∃ y : K, y ^ 2 = z ∧ sgn y = s := by
    obtain ⟨r, rfl⟩ := hsq
    have hr : r ≠ 0 := by rintro rfl; simp at hz
    by_cases h : sgn r = s
    · exact ⟨r, by ring, h⟩
    · refine ⟨-r, by ring, ?_⟩
      rw [hsgn r hr]; cases s <;> cases hsr : sgn r <;> simp_all
  have key : sqrtSel sgn s z = hex.choose := by
    unfold sqrtSel; rw [dite_eq_left_of_eq_true (eq_true hex)]
  rw [key]
  obtain ⟨h1, h2⟩ := hex.choose_spec
  refine ⟨h1, h2, ?_⟩
  intro h0; rw [h0] at h1; exact hz (by rw [← h1]; ring)

/-- A nonzero `z` with `χ z = 1` is a square. -/
theorem isSquare_of_qc [Fintype K] [DecidableEq K] {z : K} (hz : z ≠ 0)
    (h : quadraticChar K z = 1) : IsSquare z :=
  (quadraticChar_one_iff_isSquare hz).mp h

/-- In an odd pair exactly one abscissa is valid, and `pick` returns it. -/
theorem pick_spec [Fintype K] [DecidableEq K] (a b : K) {u v : K} (hu : wg a b u ≠ 0)
    (hv : wg a b v ≠ 0) (h : quadraticChar K (wg a b u) * quadraticChar K (wg a b v) = -1) :
    let x := if quadraticChar K (wg a b u) = 1 then u else v
    quadraticChar K (wg a b x) = 1 ∧ wg a b x ≠ 0 ∧ (x = u ∨ x = v) := by
  intro x
  by_cases hc : quadraticChar K (wg a b u) = 1
  · simp only [x, ite_eq_left hc]; exact ⟨hc, hu, by simp⟩
  · simp only [x, ite_eq_right hc]
    refine ⟨?_, hv, by simp⟩
    rcases qc_dichotomy hu with c | c
    · exact absurd c hc
    · rw [c] at h; linarith

/-- If one pair has odd parity, the other pair has the complementary parity. -/
theorem pair_dichotomy [Fintype K] [DecidableEq K] (a b : K) {x1 x2 x3 x4 : K}
    (h1 : wg a b x1 ≠ 0) (h2 : wg a b x2 ≠ 0) (hpar : fourProd a b x1 x2 x3 x4 = -1)
    (hA : ¬ quadraticChar K (wg a b x1) * quadraticChar K (wg a b x2) = -1) :
    quadraticChar K (wg a b x3) * quadraticChar K (wg a b x4) = -1 := by
  unfold fourProd at hpar
  have : quadraticChar K (wg a b x1) * quadraticChar K (wg a b x2) = 1 := by
    rcases qc_dichotomy h1 with c1 | c1 <;> rcases qc_dichotomy h2 with c2 | c2 <;>
      rw [c1, c2] at hA ⊢ <;> simp_all
  rw [mul_assoc, this, one_mul] at hpar
  linarith

/-- Specification of the selection rule `fbSel`. -/
theorem fbSel_spec [Fintype K] [DecidableEq K] (a b : K) (sgn : K → Bool)
    (hsgn : ∀ y : K, y ≠ 0 → sgn (-y) = !sgn y) {x1 x2 x3 x4 : K}
    (h1 : wg a b x1 ≠ 0) (h2 : wg a b x2 ≠ 0) (h3 : wg a b x3 ≠ 0) (h4 : wg a b x4 ≠ 0)
    (hpar : fourProd a b x1 x2 x3 x4 = -1) :
    let P := fbSel a b sgn x1 x2 x3 x4
    P.2 ^ 2 = wg a b P.1 ∧ P.2 ≠ 0 ∧ quadraticChar K (wg a b P.1) = 1 ∧
      ((sgn P.2 = false ∧ (P.1 = x1 ∨ P.1 = x2)) ∨ (sgn P.2 = true ∧ (P.1 = x3 ∨ P.1 = x4))) := by
  intro P
  by_cases hA : quadraticChar K (wg a b x1) * quadraticChar K (wg a b x2) = -1
  · obtain ⟨c, hz, hx⟩ := pick_spec a b h1 h2 hA
    obtain ⟨e1, e2, e3⟩ := sqrtSel_spec sgn hsgn false hz (isSquare_of_qc hz c)
    have hP : P = (if quadraticChar K (wg a b x1) = 1 then x1 else x2,
        sqrtSel sgn false (wg a b (if quadraticChar K (wg a b x1) = 1 then x1 else x2))) := by
      simp only [P, fbSel, ite_eq_left hA]
    rw [hP]
    exact ⟨e1, e3, c, Or.inl ⟨e2, hx⟩⟩
  · have hB := pair_dichotomy a b h1 h2 hpar hA
    obtain ⟨c, hz, hx⟩ := pick_spec a b h3 h4 hB
    obtain ⟨e1, e2, e3⟩ := sqrtSel_spec sgn hsgn true hz (isSquare_of_qc hz c)
    have hP : P = (if quadraticChar K (wg a b x3) = 1 then x3 else x4,
        sqrtSel sgn true (wg a b (if quadraticChar K (wg a b x3) = 1 then x3 else x4))) := by
      simp only [P, fbSel, ite_eq_right hA]
    rw [hP]
    exact ⟨e1, e3, c, Or.inr ⟨e2, hx⟩⟩

/-- `pick` is symmetric for an odd pair. -/
theorem pick_swap [Fintype K] [DecidableEq K] (a b : K) {u v : K} (hu : wg a b u ≠ 0)
    (hv : wg a b v ≠ 0) (h : quadraticChar K (wg a b u) * quadraticChar K (wg a b v) = -1) :
    (if quadraticChar K (wg a b v) = 1 then v else u) =
      (if quadraticChar K (wg a b u) = 1 then u else v) := by
  rcases qc_dichotomy hu with c1 | c1 <;> rcases qc_dichotomy hv with c2 | c2 <;>
    rw [c1, c2] at h ⊢ <;> simp_all

/-- The selection rule is symmetric within each pair. -/
theorem fbSel_swap [Fintype K] [DecidableEq K] (a b : K) (sgn : K → Bool) {x1 x2 x3 x4 : K}
    (h1 : wg a b x1 ≠ 0) (h2 : wg a b x2 ≠ 0) (h3 : wg a b x3 ≠ 0) (h4 : wg a b x4 ≠ 0)
    (hpar : fourProd a b x1 x2 x3 x4 = -1) :
    fbSel a b sgn x2 x1 x4 x3 = fbSel a b sgn x1 x2 x3 x4 := by
  by_cases hA : quadraticChar K (wg a b x1) * quadraticChar K (wg a b x2) = -1
  · have hA' : quadraticChar K (wg a b x2) * quadraticChar K (wg a b x1) = -1 := by
      rw [mul_comm]; exact hA
    simp only [fbSel, ite_eq_left hA, ite_eq_left hA', pick_swap a b h1 h2 hA]
  · have hA' : ¬ quadraticChar K (wg a b x2) * quadraticChar K (wg a b x1) = -1 := by
      rw [mul_comm]; exact hA
    have hB := pair_dichotomy a b h1 h2 hpar hA
    simp only [fbSel, ite_eq_right hA, ite_eq_right hA', pick_swap a b h3 h4 hB]

/-- Reading off a successful re-encoding check. -/
theorem ite_some_none_eq_some {α : Type*} {c : Prop} {_ : Decidable c} {x t : α}
    (h : (if c then some x else none) = some t) : c ∧ x = t := by
  by_cases hc : c
  · rw [ite_eq_left hc, Option.some.injEq] at h; exact ⟨hc, h⟩
  · rw [ite_eq_right hc] at h; exact absurd h (by simp)

theorem four_branch_proof {ι : Type*} [Fintype K] [DecidableEq K] (a b : K) (sgn : K → Bool)
    (hsgn : ∀ y : K, y ≠ 0 → sgn (-y) = !sgn y) (T : Set ι) (σ : ι → ι)
    (hσT : ∀ t ∈ T, σ t ∈ T) (hσσ : ∀ t ∈ T, σ (σ t) = t)
    (XA XB : ι → K) (hXA : Set.InjOn XA T) (hXB : Set.InjOn XB T)
    (hg : ∀ t ∈ T, wg a b (XA t) ≠ 0 ∧ wg a b (XA (σ t)) ≠ 0 ∧ wg a b (XB t) ≠ 0 ∧
      wg a b (XB (σ t)) ≠ 0)
    (hpar : ∀ t ∈ T, fourProd a b (XA t) (XA (σ t)) (XB t) (XB (σ t)) = -1) :
    let e := fourBranchEnc a b sgn σ XA XB
    (∀ t ∈ T, (e t).2 ^ 2 = wg a b (e t).1 ∧ (e t).2 ≠ 0) ∧
    (∀ t ∈ T, {u | u ∈ T ∧ e u = e t} = {t, σ t}) ∧
    (∀ B ⊆ T, (∀ t ∈ B, σ t ∉ B) → Set.InjOn e B) ∧
    ∀ (B : Set ι) (XAinv XBinv : K → ι) (rep : ι → ι), B ⊆ T → (∀ t ∈ B, σ t ∉ B) →
      (∀ t ∈ T, XAinv (XA t) = t) → (∀ t ∈ T, XBinv (XB t) = t) →
      (∀ t ∈ T, rep t ∈ B ∧ (rep t = t ∨ rep t = σ t)) →
      IsInvEncoding B e (fourBranchDec e sgn B XAinv XBinv rep) := by
  intro e
  -- specification of `e t`
  have spec : ∀ t ∈ T, (e t).2 ^ 2 = wg a b (e t).1 ∧ (e t).2 ≠ 0 ∧
      ((sgn (e t).2 = false ∧ ((e t).1 = XA t ∨ (e t).1 = XA (σ t))) ∨
        (sgn (e t).2 = true ∧ ((e t).1 = XB t ∨ (e t).1 = XB (σ t)))) := by
    intro t ht
    obtain ⟨h1, h2, h3, h4⟩ := hg t ht
    obtain ⟨e1, e2, -, e4⟩ := fbSel_spec a b sgn hsgn h1 h2 h3 h4 (hpar t ht)
    exact ⟨e1, e2, e4⟩
  have hswap : ∀ t ∈ T, e (σ t) = e t := by
    intro t ht
    obtain ⟨h1, h2, h3, h4⟩ := hg t ht
    simp only [e, fourBranchEnc, hσσ t ht]
    exact fbSel_swap a b sgn h1 h2 h3 h4 (hpar t ht)
  -- fibres
  have fib : ∀ t ∈ T, ∀ u ∈ T, e u = e t → u = t ∨ u = σ t := by
    intro t ht u hu heq
    have hσt := hσT t ht; have hσu := hσT u hu
    obtain ⟨-, -, st⟩ := spec t ht
    obtain ⟨-, -, su⟩ := spec u hu
    rw [heq] at su
    have orb : ∀ X : ι → K, Set.InjOn X T → (X u = X t ∨ X u = X (σ t) ∨
        X (σ u) = X t ∨ X (σ u) = X (σ t)) → u = t ∨ u = σ t := by
      intro X hX h
      rcases h with h | h | h | h
      · exact Or.inl (hX hu ht h)
      · exact Or.inr (hX hu hσt h)
      · right; have := hX hσu ht h; rw [← this, hσσ u hu]
      · left; have := hX hσu hσt h; rw [← hσσ u hu, this, hσσ t ht]
    rcases st with ⟨s1, x1⟩ | ⟨s1, x1⟩ <;> rcases su with ⟨s2, x2⟩ | ⟨s2, x2⟩
    · apply orb XA hXA; rcases x1 with x1 | x1 <;> rcases x2 with x2 | x2 <;>
        rw [x1] at x2 <;> simp_all
    · rw [s1] at s2; exact absurd s2 (by simp)
    · rw [s1] at s2; exact absurd s2 (by simp)
    · apply orb XB hXB; rcases x1 with x1 | x1 <;> rcases x2 with x2 | x2 <;>
        rw [x1] at x2 <;> simp_all
  have injB : ∀ B ⊆ T, (∀ t ∈ B, σ t ∉ B) → Set.InjOn e B := by
    intro B hB hBσ u hu t ht h
    rcases fib t (hB ht) u (hB hu) h with h' | h'
    · exact h'
    · exact absurd (h' ▸ hu) (hBσ t ht)
  refine ⟨fun t ht => ⟨(spec t ht).1, (spec t ht).2.1⟩, ?_, injB, ?_⟩
  · intro t ht
    ext u
    simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨hu, h⟩; exact fib t ht u hu h
    · rintro (rfl | rfl)
      · exact ⟨ht, rfl⟩
      · exact ⟨hσT t ht, hswap t ht⟩
  · intro B XAinv XBinv rep hB hBσ hXAi hXBi hrep
    refine ⟨injB B hB hBσ, fun t ht => ?_, fun P t hP => ?_⟩
    · have htT := hB ht
      have hσt := hσT t htT
      -- the recovered parameter lies in the orbit of `t`
      set s := (if sgn (e t).2 then XBinv (e t).1 else XAinv (e t).1) with hs
      have hrec : s = t ∨ s = σ t := by
        obtain ⟨-, -, st⟩ := spec t htT
        rcases st with ⟨h, x | x⟩ | ⟨h, x | x⟩ <;> simp only [hs, h, x, hXAi, hXBi, htT, hσt] <;>
          simp
      have hrepT : s ∈ T := by
        rcases hrec with h | h <;> rw [h]
        · exact htT
        · exact hσt
      obtain ⟨hmem, hor⟩ := hrep _ hrepT
      have hval : rep s = t := by
        rcases hrec with h | h <;> rcases hor with h' | h'
        · rw [h', h]
        · rw [h', h] at hmem; exact absurd hmem (hBσ t ht)
        · rw [h', h] at hmem; exact absurd hmem (hBσ t ht)
        · rw [h', h, hσσ t htT]
      unfold fourBranchDec
      dsimp only
      rw [← hs, hval, ite_eq_left ⟨ht, rfl⟩]
    · unfold fourBranchDec at hP
      dsimp only at hP
      obtain ⟨h, rfl⟩ := ite_some_none_eq_some hP
      exact h

end ElligatorPrimeJ0
