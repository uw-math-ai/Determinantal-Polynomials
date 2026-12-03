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
`Matrix.cggr_theorem_1_1_of_loewy`. `lake comparator` checks `CGGR.theorem_1_1` and
`CGGR.theorem_1_1_of_loewy` against `Audit/CGGRChallenge.lean`; the `#guard_msgs` at the end pin
the axioms of both.

* The definitions in `Statement.lean` agree with the ones the proof uses (`isIrreducible_iff`,
  `isCut_iff`, …), all by `rfl`. The exception is `IsCutTranspose`, which uses the paper's
  factorization (`q` the first nonzero row of `A[X, X̄]`, `u` the first nonzero column of
  `A[X̄, X]`), where the proof's `Matrix.IsCutTransposeAt` allows any factorization.
* `exists_paperFactorization`: at a cut of an irreducible matrix, the paper's factorization
  exists.
* `exists_cutTransposes_of_cutSeq`: a chain of the proof, with any factorizations, can be redone
  from a diagonally similar starting matrix at the same sets with the paper's factorizations. The
  two chains stay diagonally similar step by step (`Matrix.DiagSimilar.cutTranspose`).
* `cutTransposeEquivalent_of_cutTransposeEquivalentWithin`: hence the proof's chains (a list of
  cut-transposes at cuts followed by a diagonal equivalence) give `CutTransposeEquivalent`, with
  the steps indexed by `ℕ`.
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

end Bridge

theorem loewyTheorem_iff.{u, v} : LoewyTheorem.{u, v} ↔ Matrix.LoewyNoCut.{u, v} :=
  Iff.rfl

section Chain

/-! ### The paper's factorization

The proof's cut-transposes (`Matrix.IsCutTransposeAt`) may use any factorization of the cross
blocks; `IsCutTranspose` uses the paper's. -/

variable {𝔽 n : Type*} [Field 𝔽] [Fintype n] [LinearOrder n] {A A' B C : Matrix n n 𝔽}
  {X : Finset n}

/-- A cut-transpose with the paper's factorization is a cut-transpose. -/
theorem IsCutTranspose.isCutTransposeAt (h : IsCutTranspose A X A') :
    A.IsCutTransposeAt X A' := by
  obtain ⟨hX, p, q, u, v, -, -, hf, rfl⟩ := h
  exact ⟨hX, p, q, u, v, hf, rfl⟩

/-- **The paper's factorization exists** (CGGR Definition 2.10). At a cut `X` of an irreducible
matrix, `A[X, X̄] = p qᵀ` with `q` its first nonzero row, and `A[X̄, X] = u vᵀ` with `u` its
first nonzero column. Rescale any factorization `p₀ q₀ᵀ` so that `p` is `1` at the first nonzero
row `i₀`; then `q` is row `i₀`. Likewise for `u vᵀ`. -/
theorem exists_paperFactorization (hA : A.IsIrred) (hX : A.HasCut X) :
    ∃ p q u v : n → 𝔽, IsFirstNonzeroRow A X q ∧ IsFirstNonzeroCol A X u ∧
      A.IsCutFactorization X p q u v := by
  classical
  obtain ⟨p₀, q₀, u₀, v₀, hpq, huv⟩ := hX.exists_factors
  -- the first nonzero row `i₀` of `A[X, X̄]`
  have hS : (X.filter fun i ↦ ∃ j ∉ X, A i j ≠ 0).Nonempty := by
    obtain ⟨i, hi, j, hj, hij⟩ := hA.exists_ne_zero hX.nonempty hX.compl_nonempty
    exact ⟨i, Finset.mem_filter.2 ⟨hi, j, hj, hij⟩⟩
  obtain ⟨i₀, hi₀S, hi₀min⟩ := (X.filter fun i ↦ ∃ j ∉ X, A i j ≠ 0).exists_min_image id hS
  obtain ⟨hi₀, j₁, hj₁, hA₁⟩ := Finset.mem_filter.1 hi₀S
  have hp₀ : p₀ i₀ ≠ 0 := fun h ↦ hA₁ (by rw [hpq i₀ hi₀ j₁ hj₁, h, zero_mul])
  -- the first nonzero column `j₀` of `A[X̄, X]`
  have hT : (X.filter fun j ↦ ∃ i ∉ X, A i j ≠ 0).Nonempty := by
    obtain ⟨i, hi, j, hj, hij⟩ :=
      hA.exists_ne_zero hX.compl_nonempty (by rw [compl_compl]; exact hX.nonempty)
    exact ⟨j, Finset.mem_filter.2 ⟨by simpa using hj, i, Finset.mem_compl.1 hi, hij⟩⟩
  obtain ⟨j₀, hj₀T, hj₀min⟩ := (X.filter fun j ↦ ∃ i ∉ X, A i j ≠ 0).exists_min_image id hT
  obtain ⟨hj₀, i₁, hi₁, hA₂⟩ := Finset.mem_filter.1 hj₀T
  have hv₀ : v₀ j₀ ≠ 0 := fun h ↦ hA₂ (by rw [huv j₀ hj₀ i₁ hi₁, h, mul_zero])
  refine ⟨fun i ↦ p₀ i / p₀ i₀, fun j ↦ A i₀ j, fun i ↦ A i j₀, fun j ↦ v₀ j / v₀ j₀,
    ⟨i₀, hi₀, ⟨j₁, hj₁, hA₁⟩, fun i hi hlt j hj ↦ ?_, fun j _ ↦ rfl⟩,
    ⟨j₀, hj₀, ⟨i₁, hi₁, hA₂⟩, fun j hj hlt i hi ↦ ?_, fun i _ ↦ rfl⟩,
    fun i hi j hj ↦ ?_, fun j hj i hi ↦ ?_⟩
  · by_contra h
    exact (hi₀min i (Finset.mem_filter.2 ⟨hi, j, hj, h⟩)).not_gt hlt
  · by_contra h
    exact (hj₀min j (Finset.mem_filter.2 ⟨hj, i, hi, h⟩)).not_gt hlt
  · beta_reduce
    rw [hpq i hi j hj, hpq i₀ hi₀ j hj]
    field_simp
  · beta_reduce
    rw [huv j hj i hi, huv j₀ hj₀ i hi]
    field_simp

/-- A cut-transpose preserves principal minors (CGGR Lemma 2.12, which holds for any
factorization). -/
theorem IsCutTranspose.principalMinorEquivalent (h : IsCutTranspose A X A') :
    A.PrincipalMinorEquivalent A' := by
  obtain ⟨-, p, q, u, v, hf, rfl⟩ := h.isCutTransposeAt
  exact Matrix.principalMinorEquivalent_cutTranspose hf

/-- **Changing the factorizations along a chain.** Let `A'` be diagonally similar to an
irreducible `A`. A cut sequence from `A` to `C`, with any factorizations, gives cut-transposes
from `A'` at the same sets, each with the paper's factorization, indexed by `ℕ` and ending at a
matrix diagonally similar to `C`.

At each step both matrices are irreducible and the set is a cut of both (diagonal similarity
preserves both), and cut-transposing diagonally similar irreducible matrices at a common cut, with
any factorizations, gives diagonally similar matrices (`Matrix.DiagSimilar.cutTranspose`, which
contains CGGR Remark 2.11). -/
theorem exists_cutTransposes_of_cutSeq {Xs : List (Finset n)} (h : Matrix.CutSeq A Xs C)
    (hA : A.IsIrred) (hA' : Matrix.DiagSimilar A' A) :
    ∃ (X : ℕ → Finset n) (M : ℕ → Matrix n n 𝔽), M 0 = A' ∧ Matrix.DiagSimilar (M Xs.length) C ∧
      ∀ i < Xs.length, IsCutTranspose (M i) (X i) (M (i + 1)) := by
  induction h generalizing A' with
  | nil A => exact ⟨fun _ ↦ ∅, fun _ ↦ A', rfl, hA', fun i hi ↦ absurd hi (Nat.not_lt_zero i)⟩
  | @cons A B C X Xs hstep _ ih =>
    obtain ⟨hX, p, q, u, v, hf, rfl⟩ := hstep
    have hX' : A'.HasCut X := hA'.hasCut_iff.2 hX
    obtain ⟨p', q', u', v', hq', hu', hf'⟩ := exists_paperFactorization (hA'.isIrred_iff.2 hA) hX'
    obtain ⟨X', M, h0, hk, hM⟩ := ih (hA.cutTranspose hX.nonempty hX.compl_nonempty hf)
      (hA'.cutTranspose hA hX.nonempty hX.compl_nonempty hf' hf)
    refine ⟨fun i ↦ Nat.casesOn i X X', fun i ↦ Nat.casesOn i A' M, rfl, hk, fun i hi ↦ ?_⟩
    cases i with
    | zero =>
      change IsCutTranspose A' X (M 0)
      rw [h0]
      exact ⟨hX', p', q', u', v', hq', hu', hf', rfl⟩
    | succ i => exact hM i (by simpa using hi)

/-- The proof's chains (a list of cut-transposes at cuts, with any factorizations, then a
diagonal equivalence) give the chains of `Theorem_1_1`, with the paper's factorizations. -/
theorem cutTransposeEquivalent_of_cutTransposeEquivalentWithin {N : ℕ} (hA : A.IsIrred)
    (h : A.CutTransposeEquivalentWithin N B) : CutTransposeEquivalent N A B := by
  obtain ⟨Xs, hlen, C, hseq, hCB⟩ := h
  obtain ⟨X, M, h0, hC, hM⟩ := exists_cutTransposes_of_cutSeq hseq hA (.refl A)
  exact ⟨Xs.length, X, M, hlen, h0, hM, diagEquivalent_iff.2 (hC.diagEquivalent.trans hCB)⟩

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

/-- **CGGR Theorem 1.1**, assuming Loewy's theorem. -/
theorem theorem_1_1_of_loewy (hL : LoewyTheorem.{u, max u v}) : Theorem_1_1.{u, v} := by
  intro 𝔽 _ n _ _ _ A B hA hB
  refine ⟨fun h ↦ ?_, fun h ↦ principalMinorEquivalent_iff.2 h.principalMinorEquivalent⟩
  exact cutTransposeEquivalent_of_cutTransposeEquivalentWithin (isIrreducible_iff.1 hA)
    ((Matrix.cggr_theorem_1_1_of_loewy (loewyTheorem_iff.1 hL) (isIrreducible_iff.1 hA)
      (isIrreducible_iff.1 hB)).1 (principalMinorEquivalent_iff.1 h))

/-- **CGGR Theorem 1.1**, unconditionally: Loewy's theorem is `Matrix.loewyNoCut_holds`, proved
in `DetPoly/Loewy/`. -/
theorem theorem_1_1 : Theorem_1_1.{u, v} :=
  theorem_1_1_of_loewy (loewyTheorem_iff.2 Matrix.loewyNoCut_holds)

/-- info: 'CGGR.theorem_1_1_of_loewy' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms theorem_1_1_of_loewy

/-- info: 'CGGR.theorem_1_1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms theorem_1_1

end CGGR
