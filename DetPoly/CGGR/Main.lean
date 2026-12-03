/-
Copyright (c) 2026 University of Washington Math AI Lab. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import DetPoly.CGGR.Statement
public import DetPoly.CGGR.Theorems

/-!
# CGGR Theorem 1.1: proof of the audited statement

This file proves `CGGR.Theorem_1_1`, stated in `DetPoly/CGGR/Statement.lean`, from
`Matrix.cggr_theorem_1_1_of_loewy`. The `#guard_msgs` at the end pin the axioms of the two main
theorems.

* The definitions in `Statement.lean` agree with the ones the proof uses (`isIrreducible_iff`,
  `isCut_iff`, …), all by `rfl`.
* `CutTransposeChain.principalMinorEquivalent`: each step preserves principal minors, by CGGR
  Lemma 2.12, which needs only a factorization. At `X = ∅` the step is a transpose.
* `cutTransposeChain_of_cutTransposeEquivalentWithin`: the proof produces chains of exact
  cut-transposes at cuts, followed by one diagonal equivalence. Such a chain becomes a chain in
  the paper's form with the same number of steps, or one step if there are none: the final
  diagonal equivalence is absorbed into the last step, which moves from `X` to `Xᶜ` when the
  equivalence involves a transpose (`ct(A, Xᶜ) = ct(A, X)ᵀ`).
-/

public section

namespace CGGR

open scoped Matrix

section Bridge

variable {𝔽 n : Type*} [Field 𝔽] [Fintype n] [DecidableEq n]

/-! ### The definitions agree with the ones the proof uses -/

omit [Fintype n] in
theorem principalMinorEquivalent_iff {A B : Matrix n n 𝔽} :
    PrincipalMinorEquivalent A B ↔ A.PrincipalMinorEquivalent B :=
  Iff.rfl

omit [Fintype n] [DecidableEq n] in
theorem isIrreducible_iff {A : Matrix n n 𝔽} : IsIrreducible A ↔ A.IsIrred :=
  Iff.rfl

theorem isCut_iff {A : Matrix n n 𝔽} {X : Finset n} : IsCut A X ↔ A.HasCut X :=
  Iff.rfl

omit [Fintype n] [DecidableEq n] in
theorem isCutFactorization_iff {A : Matrix n n 𝔽} {X : Finset n} {p q u v : n → 𝔽} :
    IsCutFactorization A X p q u v ↔ A.IsCutFactorization X p q u v :=
  Iff.rfl

omit [Fintype n] in
theorem cutTranspose_eq (A : Matrix n n 𝔽) (X : Finset n) (p q u v : n → 𝔽) :
    cutTranspose A X p q u v = A.cutTranspose X p q u v :=
  rfl

theorem diagSimilar_iff {A B : Matrix n n 𝔽} : DiagSimilar A B ↔ Matrix.DiagSimilar A B :=
  Iff.rfl

theorem diagEquivalent_iff {A B : Matrix n n 𝔽} :
    DiagEquivalent A B ↔ Matrix.DiagEquivalent A B :=
  Iff.rfl

theorem isCutTransposeStep_iff {A A' : Matrix n n 𝔽} {X : Finset n} :
    IsCutTransposeStep A X A' ↔ (X = ∅ ∨ X = Finset.univ ∨ A.HasCut X) ∧
      ∃ p q u v : n → 𝔽, A.IsCutFactorization X p q u v ∧
        Matrix.DiagSimilar A' (A.cutTranspose X p q u v) :=
  Iff.rfl

end Bridge

theorem loewyTheorem_iff.{u, v} : LoewyTheorem.{u, v} ↔ Matrix.LoewyNoCut.{u, v} :=
  Iff.rfl

section Chain

variable {𝔽 n : Type*} [Field 𝔽] [Fintype n] [DecidableEq n] {A A' B C : Matrix n n 𝔽}
  {X : Finset n}

/-! ### Steps -/

/-- A step preserves principal minors (CGGR Lemma 2.12, for any factorization). -/
theorem IsCutTransposeStep.principalMinorEquivalent (h : IsCutTransposeStep A X A') :
    A.PrincipalMinorEquivalent A' := by
  obtain ⟨-, p, q, u, v, hf, hd⟩ := isCutTransposeStep_iff.1 h
  exact (Matrix.principalMinorEquivalent_cutTranspose hf).trans hd.symm.principalMinorEquivalent

/-- An exact cut-transpose at a cut is a step. -/
theorem isCutTransposeStep_of_isCutTransposeAt (h : A.IsCutTransposeAt X A') :
    IsCutTransposeStep A X A' := by
  obtain ⟨hX, p, q, u, v, hf, rfl⟩ := h
  exact isCutTransposeStep_iff.2 ⟨Or.inr (Or.inr hX), p, q, u, v, hf, .refl _⟩

/-- The step at `[n]` does nothing. -/
theorem isCutTransposeStep_univ (A : Matrix n n 𝔽) : IsCutTransposeStep A Finset.univ A := by
  refine isCutTransposeStep_iff.2 ⟨Or.inr (Or.inl rfl), 0, 0, 0, 0, ⟨by simp, by simp⟩, ?_⟩
  convert Matrix.DiagSimilar.refl A
  ext i j
  simp [Matrix.cutTranspose]

/-- A step can end at any matrix diagonally similar to its end. -/
theorem IsCutTransposeStep.of_diagSimilar (h : IsCutTransposeStep A X A')
    (hB : Matrix.DiagSimilar B A') : IsCutTransposeStep A X B := by
  obtain ⟨hX, p, q, u, v, hf, hd⟩ := isCutTransposeStep_iff.1 h
  exact isCutTransposeStep_iff.2 ⟨hX, p, q, u, v, hf, hB.trans hd⟩

/-- A step at `X` ending at `A'` gives a step at `Xᶜ` ending at any matrix diagonally similar to
`A'ᵀ`, since `ct(A, Xᶜ) = ct(A, X)ᵀ` (`Matrix.cutTranspose_compl`). -/
theorem IsCutTransposeStep.compl (h : IsCutTransposeStep A X A')
    (hB : Matrix.DiagSimilar B A'ᵀ) : IsCutTransposeStep A Xᶜ B := by
  obtain ⟨hX, p, q, u, v, hf, hd⟩ := isCutTransposeStep_iff.1 h
  refine isCutTransposeStep_iff.2 ⟨?_, u, v, p, q, hf.compl, ?_⟩
  · rcases hX with rfl | rfl | hX
    · exact Or.inr (Or.inl (by simp))
    · exact Or.inl (by simp)
    · exact Or.inr (Or.inr hX.compl)
  · rw [Matrix.cutTranspose_compl]
    exact hB.trans hd.transpose

/-! ### Chains -/

/-- The easy direction of Theorem 1.1: every step preserves principal minors. -/
theorem CutTransposeChain.principalMinorEquivalent {N : ℕ} (h : CutTransposeChain N A B) :
    A.PrincipalMinorEquivalent B := by
  obtain ⟨k, X, M, -, rfl, rfl, h⟩ := h
  suffices ∀ j ≤ k, (M 0).PrincipalMinorEquivalent (M j) from this k le_rfl
  intro j hj
  induction j with
  | zero => exact .refl _
  | succ j ih => exact (ih (by omega)).trans (h j (by omega)).principalMinorEquivalent

/-- A cut sequence of length `k` gives `k` steps. -/
theorem exists_steps_of_cutSeq {Xs : List (Finset n)} (h : Matrix.CutSeq A Xs C) :
    ∃ (X : ℕ → Finset n) (M : ℕ → Matrix n n 𝔽), M 0 = A ∧ M Xs.length = C ∧
      ∀ i < Xs.length, IsCutTransposeStep (M i) (X i) (M (i + 1)) := by
  induction h with
  | nil A => exact ⟨fun _ ↦ ∅, fun _ ↦ A, rfl, rfl, fun i hi ↦ absurd hi (Nat.not_lt_zero i)⟩
  | @cons A B C X Xs hstep _ ih =>
    obtain ⟨X', M, h0, hk, hM⟩ := ih
    refine ⟨fun i ↦ Nat.casesOn i X X', fun i ↦ Nat.casesOn i A M, rfl, hk, fun i hi ↦ ?_⟩
    cases i with
    | zero =>
      change IsCutTransposeStep A X (M 0)
      rw [h0]
      exact isCutTransposeStep_of_isCutTransposeAt hstep
    | succ i => exact hM i (by simpa using hi)

/-- `k ≥ 1` steps from `A` to `C`, with `C` diagonally equivalent to `B`, can be changed into `k`
steps from `A` to `B` by changing the last step. -/
theorem exists_steps_of_diagEquivalent {k : ℕ} (hk : k ≠ 0) {X : ℕ → Finset n}
    {M : ℕ → Matrix n n 𝔽} (h0 : M 0 = A) (hC : M k = C)
    (hM : ∀ i < k, IsCutTransposeStep (M i) (X i) (M (i + 1)))
    (hCB : Matrix.DiagEquivalent C B) :
    ∃ (X' : ℕ → Finset n) (M' : ℕ → Matrix n n 𝔽), M' 0 = A ∧ M' k = B ∧
      ∀ i < k, IsCutTransposeStep (M' i) (X' i) (M' (i + 1)) := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk
  have hlast := hM j (Nat.lt_succ_self j)
  rw [hC] at hlast
  obtain ⟨Y, hY⟩ : ∃ Y, IsCutTransposeStep (M j) Y B := by
    rcases hCB with hd | hd
    · exact ⟨X j, hlast.of_diagSimilar hd.symm⟩
    · exact ⟨(X j)ᶜ, hlast.compl (by simpa using hd.transpose.symm)⟩
  refine ⟨fun i ↦ if i = j then Y else X i, fun i ↦ if i = j + 1 then B else M i,
    by simp [h0], by simp, fun i hi ↦ ?_⟩
  rcases (Nat.lt_succ_iff.1 hi).lt_or_eq with hi | rfl
  · simpa [hi.ne, show i ≠ j + 1 by omega] using hM i (by omega)
  · simpa using hY

/-- The chains produced by the proof (exact cut-transposes at cuts, then a diagonal equivalence)
give chains in the paper's form, of the same length, or of length `1` if there are no steps. -/
theorem cutTransposeChain_of_cutTransposeEquivalentWithin {N : ℕ} (hN : 1 < N)
    (h : A.CutTransposeEquivalentWithin N B) : CutTransposeChain N A B := by
  obtain ⟨Xs, hlen, C, hseq, hCB⟩ := h
  obtain ⟨X, M, h0, hC, hM⟩ := exists_steps_of_cutSeq hseq
  rcases Nat.eq_zero_or_pos Xs.length with hz | hpos
  · -- No steps, so `C = A`: start from the trivial step at `[n]`.
    have hCA : C = A := by rw [← hC, hz, h0]
    obtain ⟨X', M', h0', hB, hM'⟩ := exists_steps_of_diagEquivalent one_ne_zero
      (X := fun _ ↦ Finset.univ) (M := fun _ ↦ A) rfl rfl
      (fun _ _ ↦ isCutTransposeStep_univ A) (hCA ▸ hCB)
    exact ⟨1, X', M', hN, h0', hB, hM'⟩
  · obtain ⟨X', M', h0', hB, hM'⟩ := exists_steps_of_diagEquivalent hpos.ne' h0 hC hM hCB
    exact ⟨Xs.length, X', M', hlen, h0', hB, hM'⟩

end Chain

/-! ### Theorem 1.1 -/

universe u v

/-- **CGGR Theorem 1.1**, assuming Loewy's theorem. No `sorry`. -/
theorem theorem_1_1_of_loewy (hL : LoewyTheorem.{u, max u v}) : Theorem_1_1.{u, v} := by
  intro 𝔽 _ n _ _ _ A B hA hB
  refine ⟨fun h ↦ ?_, fun h ↦ principalMinorEquivalent_iff.2 h.principalMinorEquivalent⟩
  have hN : 1 < 2 * Fintype.card n := by
    have := Fintype.card_pos (α := n)
    omega
  exact cutTransposeChain_of_cutTransposeEquivalentWithin hN
    ((Matrix.cggr_theorem_1_1_of_loewy (loewyTheorem_iff.1 hL) (isIrreducible_iff.1 hA)
      (isIrreducible_iff.1 hB)).1 (principalMinorEquivalent_iff.1 h))

/-- **CGGR Theorem 1.1.** Depends on `sorryAx`, through the unproved Loewy theorem
`Matrix.loewyNoCut_holds`. -/
theorem theorem_1_1 : Theorem_1_1.{u, v} :=
  theorem_1_1_of_loewy (loewyTheorem_iff.2 Matrix.loewyNoCut_holds)

/-- info: 'CGGR.theorem_1_1_of_loewy' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms theorem_1_1_of_loewy

/-- info: 'CGGR.theorem_1_1' depends on axioms: [propext, sorryAx, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms theorem_1_1

end CGGR
