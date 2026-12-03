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
`Matrix.cggr_theorem_1_1_of_loewy`. `lake comparator` checks `CGGR.theorem_1_1_of_loewy` against
`Audit/CGGRChallenge.lean`; the `#guard_msgs` at the end pin the axioms of the two main theorems.

* The definitions in `Statement.lean` agree with the ones the proof uses (`isIrreducible_iff`,
  `isCut_iff`, …), all by `rfl`.
* `cutTransposeEquivalent_of_cutTransposeEquivalentWithin`: the proof produces a list of
  cut-transposes at cuts followed by a diagonal equivalence, which is `CutTransposeEquivalent`
  with the steps indexed by `ℕ`.
* `CutTransposeEquivalent.principalMinorEquivalent`: each cut-transpose preserves principal minors,
  by CGGR Lemma 2.12, which needs only a factorization.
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

theorem isCutTranspose_iff {A A' : Matrix n n 𝔽} {X : Finset n} :
    IsCutTranspose A X A' ↔ A.IsCutTransposeAt X A' :=
  Iff.rfl

end Bridge

theorem loewyTheorem_iff.{u, v} : LoewyTheorem.{u, v} ↔ Matrix.LoewyNoCut.{u, v} :=
  Iff.rfl

section Chain

variable {𝔽 n : Type*} [Field 𝔽] [Fintype n] [DecidableEq n] {A A' B C : Matrix n n 𝔽}
  {X : Finset n}

/-- A cut-transpose preserves principal minors (CGGR Lemma 2.12, for any factorization). -/
theorem IsCutTranspose.principalMinorEquivalent (h : IsCutTranspose A X A') :
    A.PrincipalMinorEquivalent A' := by
  obtain ⟨-, p, q, u, v, hf, rfl⟩ := isCutTranspose_iff.1 h
  exact Matrix.principalMinorEquivalent_cutTranspose hf

/-- A cut sequence of length `k` gives `k` cut-transposes, indexed by `ℕ`. -/
theorem exists_cutTransposes_of_cutSeq {Xs : List (Finset n)} (h : Matrix.CutSeq A Xs C) :
    ∃ (X : ℕ → Finset n) (M : ℕ → Matrix n n 𝔽), M 0 = A ∧ M Xs.length = C ∧
      ∀ i < Xs.length, IsCutTranspose (M i) (X i) (M (i + 1)) := by
  induction h with
  | nil A => exact ⟨fun _ ↦ ∅, fun _ ↦ A, rfl, rfl, fun i hi ↦ absurd hi (Nat.not_lt_zero i)⟩
  | @cons A B C X Xs hstep _ ih =>
    obtain ⟨X', M, h0, hk, hM⟩ := ih
    refine ⟨fun i ↦ Nat.casesOn i X X', fun i ↦ Nat.casesOn i A M, rfl, hk, fun i hi ↦ ?_⟩
    cases i with
    | zero =>
      change IsCutTranspose A X (M 0)
      rw [h0]
      exact isCutTranspose_iff.2 hstep
    | succ i => exact hM i (by simpa using hi)

/-- The proof's chains (a list of cut-transposes at cuts, then a diagonal equivalence) are the
chains of `Theorem_1_1`. -/
theorem cutTransposeEquivalent_of_cutTransposeEquivalentWithin {N : ℕ}
    (h : A.CutTransposeEquivalentWithin N B) : CutTransposeEquivalent N A B := by
  obtain ⟨Xs, hlen, C, hseq, hCB⟩ := h
  obtain ⟨X, M, h0, hC, hM⟩ := exists_cutTransposes_of_cutSeq hseq
  exact ⟨Xs.length, X, M, hlen, h0, hM, hC ▸ diagEquivalent_iff.2 hCB⟩

/-- The easy direction of Theorem 1.1: cut-transposes and diagonal equivalence preserve principal
minors. -/
theorem CutTransposeEquivalent.principalMinorEquivalent {N : ℕ}
    (h : CutTransposeEquivalent N A B) : A.PrincipalMinorEquivalent B := by
  obtain ⟨k, X, M, -, rfl, hM, hB⟩ := h
  suffices ∀ j ≤ k, (M 0).PrincipalMinorEquivalent (M j) from
    (this k le_rfl).trans (diagEquivalent_iff.1 hB).principalMinorEquivalent
  intro j hj
  induction j with
  | zero => exact .refl _
  | succ j ih => exact (ih (by omega)).trans (hM j (by omega)).principalMinorEquivalent

end Chain

/-! ### Theorem 1.1 -/

universe u v

/-- **CGGR Theorem 1.1**, assuming Loewy's theorem. No `sorry`. -/
theorem theorem_1_1_of_loewy (hL : LoewyTheorem.{u, max u v}) : Theorem_1_1.{u, v} := by
  intro 𝔽 _ n _ _ _ A B hA hB
  refine ⟨fun h ↦ ?_, fun h ↦ principalMinorEquivalent_iff.2 h.principalMinorEquivalent⟩
  exact cutTransposeEquivalent_of_cutTransposeEquivalentWithin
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
