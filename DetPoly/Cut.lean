/-
Copyright (c) 2026 University of Washington Math AI Lab. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Grant Yang
-/

module

public import DetPoly.Basic

/-! # Cuts of matrices -/

@[expose] public section

variable {𝔽 n : Type*} [Fintype n] [DecidableEq n]

/-- A matrix has rank `≤ 1` iff it is an outer product `u vᵀ`. Mathlib has the `←` direction
(`Matrix.rank_vecMulVec_le`) and the module version (`Submodule.finrank_le_one_iff_isPrincipal`).
-/
theorem Matrix.rank_le_one_iff_eq_vecMulVec [Field 𝔽] {m p : Type*} [Fintype p]
    (M : Matrix m p 𝔽) : M.rank ≤ 1 ↔ ∃ u v, M = vecMulVec u v := by
  refine ⟨fun h ↦ ?_, fun ⟨u, v, h⟩ ↦ h ▸ rank_vecMulVec_le u v⟩
  have := FiniteDimensional.span_of_finite 𝔽 (Set.finite_range M.col)
  rw [rank_eq_finrank_span_cols, Submodule.finrank_le_one_iff_isPrincipal,
    Submodule.isPrincipal_iff] at h
  obtain ⟨u, hu⟩ := h
  have : ∀ j, ∃ c : 𝔽, c • u = M.col j := fun j ↦
    Submodule.mem_span_singleton.mp (hu ▸ Submodule.subset_span ⟨j, rfl⟩)
  choose c hc using this
  refine ⟨u, c, ?_⟩
  ext i j
  rw [vecMulVec_apply, ← col_apply M j i, ← hc j, Pi.smul_apply, smul_eq_mul, mul_comm]

/-- `A` has a cut at `X`: `2 ≤ |X| ≤ n - 2`, `rk A[X,Xᶜ] ≤ 1` and `rk A[Xᶜ,X] ≤ 1`. Proofs
use the factorization form `rank_le_one_iff_eq_vecMulVec`. The definition is symmetric in
`X ↔ Xᶜ` (`HasCut.compl`). -/
def Matrix.HasCut [Field 𝔽] (A : Matrix n n 𝔽) (X : Finset n) : Prop :=
  2 ≤ X.card ∧ 2 ≤ Xᶜ.card ∧
    (A.finsetSubmatrix X Xᶜ).rank ≤ 1 ∧
    (A.finsetSubmatrix Xᶜ X).rank ≤ 1

/-- The complement of a cut is a cut. -/
theorem Matrix.HasCut.compl [Field 𝔽] {A : Matrix n n 𝔽} {X : Finset n} (h : A.HasCut X) :
    A.HasCut Xᶜ := by
  obtain ⟨h₁, h₂, h₃, h₄⟩ := h
  exact ⟨h₂, by rwa [compl_compl], by rwa [compl_compl], by rwa [compl_compl]⟩

end
