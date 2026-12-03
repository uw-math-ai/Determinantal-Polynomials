/-
Copyright (c) 2026 University of Washington Math AI Lab. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anders Lewis
-/
module

public import DetPoly.Cut
public import DetPoly.DiagSimilar
public import DetPoly.IrreducibleMatrix

/-!
# Cut-transposes

Write a matrix with a cut `X` as `A[X,Xᶜ] = p qᵀ` and `A[Xᶜ,X] = u vᵀ`. Its cut-transpose keeps
`A[X,X]`, transposes `A[Xᶜ,Xᶜ]` and swaps the factors (Chatterjee–Ghosh–Gurjar–Raj,
Definition 2.10):
`ct_X(A) = [[A[X,X], p uᵀ], [q vᵀ, A[Xᶜ,Xᶜ]ᵀ]]`.

Keeping a side `S` and collapsing `Sᶜ` to a single vertex gives the bordered matrix
`[[A[S,S], e], [fᵀ, 0]]` (`Matrix.collapseCompl`), where `e` and `f` are the factors through
which `S` exits to and is entered from `Sᶜ`.

## Main definitions and results

* `Matrix.cutTranspose`: the cut-transpose `ct_X(A)` for given factors.
* `Matrix.collapseCompl`: the side `S` of `A` with `Sᶜ` collapsed to a single vertex.
* `Matrix.cutTranspose_compl`: cut-transposing at `Xᶜ` gives the transpose of `ct_X(A)`.
* `Matrix.HasCut.exists_factors`: the cross blocks of a cut have rank-one factorizations.

## Implementation notes

The factors are arguments rather than chosen, so the results hold for every rank-one
factorization; `Matrix.HasCut.exists_factors` provides one. Following the project convention,
they are total functions `n → 𝔽` with hypotheses guarded by `i ∈ X`.
-/

@[expose] public section

namespace Matrix

variable {R 𝔽 n : Type*} [Fintype n] [DecidableEq n]

section Defs

variable [CommRing R]

/-- The cut-transpose `ct_X(A)` for the factorization `A[X,Xᶜ] = p qᵀ`, `A[Xᶜ,X] = u vᵀ`. It
keeps `A[X,X]`, transposes `A[Xᶜ,Xᶜ]`, and has cross blocks `p uᵀ` and `q vᵀ`. -/
def cutTranspose (A : Matrix n n R) (X : Finset n) (p q u v : n → R) : Matrix n n R :=
  fun i j ↦ if i ∈ X then (if j ∈ X then A i j else p i * u j)
    else (if j ∈ X then q i * v j else A j i)

/-- The side `S` of `A` with `Sᶜ` collapsed to the single vertex `none`: the bordered matrix
`[[A[S,S], e], [fᵀ, 0]]`, where `e` is the exit vector of `S` (the column factor of `A[S,Sᶜ]`)
and `f` is its entry vector (the row factor of `A[Sᶜ,S]`). -/
def collapseCompl (A : Matrix n n R) (S : Finset n) (e f : n → R) :
    Matrix (Option S) (Option S) R
  | some j, some k => A j k
  | some j, none => e j
  | none, some k => f k
  | none, none => 0

/-- Cut-transposing at `Xᶜ` (with the factors relabelled) gives the transpose. -/
theorem cutTranspose_compl (A : Matrix n n R) (X : Finset n) (p q u v : n → R) :
    A.cutTranspose Xᶜ u v p q = (A.cutTranspose X p q u v)ᵀ := by
  ext i j
  by_cases hi : i ∈ X <;> by_cases hj : j ∈ X <;> simp [cutTranspose, hi, hj, mul_comm]

end Defs

variable [Field 𝔽] {A : Matrix n n 𝔽} {X : Finset n}

/-- A cut gives rank-one factorizations `A[X,Xᶜ] = p qᵀ` and `A[Xᶜ,X] = u vᵀ`. -/
theorem HasCut.exists_factors (h : A.HasCut X) :
    ∃ p q u v : n → 𝔽, (∀ i ∈ X, ∀ j ∉ X, A i j = p i * q j) ∧
      ∀ i ∈ X, ∀ j ∉ X, A j i = u j * v i := by
  obtain ⟨-, -, h₁, h₂⟩ := h
  obtain ⟨p, q, hpq⟩ := (rank_le_one_iff_eq_vecMulVec _).1 h₁
  obtain ⟨u, v, huv⟩ := (rank_le_one_iff_eq_vecMulVec _).1 h₂
  refine ⟨fun i ↦ if hi : i ∈ X then p ⟨i, hi⟩ else 0,
    fun j ↦ if hj : j ∈ Xᶜ then q ⟨j, hj⟩ else 0,
    fun j ↦ if hj : j ∈ Xᶜ then u ⟨j, hj⟩ else 0,
    fun i ↦ if hi : i ∈ X then v ⟨i, hi⟩ else 0, fun i hi j hj ↦ ?_, fun i hi j hj ↦ ?_⟩
  · simpa [hi, hj, vecMulVec_apply] using congrFun₂ hpq ⟨i, hi⟩ ⟨j, Finset.mem_compl.2 hj⟩
  · simpa [hi, hj, vecMulVec_apply] using congrFun₂ huv ⟨j, Finset.mem_compl.2 hj⟩ ⟨i, hi⟩

end Matrix

end
