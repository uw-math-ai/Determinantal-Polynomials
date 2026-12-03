/-
Copyright (c) 2026 University of Washington Math AI Lab. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anders Lewis
-/
module

public import DetPoly.CutTranspose

/-!
# Cleanness is local along splits

Call a square matrix *clean* if it is diagonally similar to its transpose. Let `X` split `A`:
`A[X,Xᶜ] = p qᵀ` and `A[Xᶜ,X] = u vᵀ`. Then `A` is the gluing of its two sides
`A.collapseCompl X p v` and `A.collapseCompl Xᶜ u q` along the collapsed vertex, and `A` is clean
iff both sides are. Iterating, a matrix is clean iff every node of a split decomposition is.

Together with `Matrix.IsIrred.diagEquivalent_cutTranspose_iff`, this says a cut `X` is harmless
iff all nodes on one of its two sides are clean.

## Main results

* `Matrix.diagSimilar_transpose_of_collapseCompl`: if both sides are clean, so is `A`.
* `Matrix.collapseCompl_diagSimilar_transpose`: if `A` is clean and `A[X,Xᶜ] ≠ 0`, the `X`-side
  is clean.
* `Matrix.diagSimilar_transpose_iff_collapseCompl`: `A` is clean iff both sides are, when
  `A[X,Xᶜ] ≠ 0`.
* `Matrix.IsIrred.diagSimilar_transpose_iff_collapseCompl`: the same for irreducible `A`.

The nondegeneracy hypothesis is needed: if `A` is block diagonal and symmetric, the factors can
be `p ≠ 0`, `q = u = v = 0`, and then the `X`-side has a nonzero last column but a zero last row.
-/

@[expose] public section

namespace Matrix

variable {𝔽 n : Type*} [Fintype n] [DecidableEq n] [Field 𝔽]
  {A : Matrix n n 𝔽} {X : Finset n} {p q u v : n → 𝔽}

/-- If both sides of a split are clean, then so is the whole matrix. -/
theorem diagSimilar_transpose_of_collapseCompl
    (hpq : ∀ i ∈ X, ∀ j ∉ X, A i j = p i * q j) (huv : ∀ i ∈ X, ∀ j ∉ X, A j i = u j * v i)
    (hX : DiagSimilar (A.collapseCompl X p v) (A.collapseCompl X p v)ᵀ)
    (hXc : DiagSimilar (A.collapseCompl Xᶜ u q) (A.collapseCompl Xᶜ u q)ᵀ) :
    DiagSimilar A Aᵀ := by
  simp only [diagSimilar_iff_forall_apply, Units.val_inv_eq_inv_val] at hX hXc ⊢
  obtain ⟨d, hd⟩ := hX
  obtain ⟨e, he⟩ := hXc
  -- the two collapsed vertices fix how the two scalings are matched up
  have hp : ∀ (i : n) (hi : i ∈ X), p i = d (some ⟨i, hi⟩) * v i * (d none : 𝔽)⁻¹ :=
    fun i hi ↦ by simpa [collapseCompl] using hd (some ⟨i, hi⟩) none
  have hu : ∀ (j : n) (hj : j ∉ X),
      u j = e (some ⟨j, Finset.mem_compl.2 hj⟩) * q j * (e none : 𝔽)⁻¹ :=
    fun j hj ↦ by simpa [collapseCompl] using he (some ⟨j, Finset.mem_compl.2 hj⟩) none
  refine ⟨fun i ↦ if hi : i ∈ X then d (some ⟨i, hi⟩) * e none
    else e (some ⟨i, Finset.mem_compl.2 hi⟩) * d none, fun i j ↦ ?_⟩
  by_cases hi : i ∈ X <;> by_cases hj : j ∈ X <;>
    simp only [hi, hj, dite_true, dite_false, Units.val_mul, transpose_apply]
  · have h := hd (some ⟨i, hi⟩) (some ⟨j, hj⟩)
    simp only [collapseCompl, transpose_apply] at h
    rw [h]; field_simp
  · rw [hpq i hi j hj, huv i hi j hj, hp i hi, hu j hj]; field_simp
  · rw [huv j hj i hi, hpq j hj i hi, hp j hj, hu i hi]; field_simp
  · have h := he (some ⟨i, Finset.mem_compl.2 hi⟩) (some ⟨j, Finset.mem_compl.2 hj⟩)
    simp only [collapseCompl, transpose_apply] at h
    rw [h]; field_simp

/-- If `A` is clean and `A[X,Xᶜ] ≠ 0`, then the `X`-side of the split is clean. -/
theorem collapseCompl_diagSimilar_transpose (hA : DiagSimilar A Aᵀ)
    (hpq : ∀ i ∈ X, ∀ j ∉ X, A i j = p i * q j) (huv : ∀ i ∈ X, ∀ j ∉ X, A j i = u j * v i)
    (hne : ∃ i ∈ X, ∃ j ∉ X, A i j ≠ 0) :
    DiagSimilar (A.collapseCompl X p v) (A.collapseCompl X p v)ᵀ := by
  simp only [diagSimilar_iff_forall_apply, Units.val_inv_eq_inv_val] at hA ⊢
  obtain ⟨D, hD⟩ := hA
  obtain ⟨i₀, hi₀, k, hk, hne⟩ := hne
  have hq : q k ≠ 0 := right_ne_zero_of_mul (hpq i₀ hi₀ k hk ▸ hne)
  have hu : u k ≠ 0 := by
    have h := hD i₀ k
    rw [transpose_apply, huv i₀ hi₀ k hk] at h
    exact fun h0 ↦ hne (by rw [h, h0]; ring)
  -- the collapsed vertex gets scale `c = D k * q k / u k`
  set c : 𝔽ˣ := Units.mk0 (D k * q k / u k) (by simp [hq, hu])
  have hp : ∀ i ∈ X, p i = D i * v i * (c : 𝔽)⁻¹ := fun i hi ↦ by
    have h := hD i k
    rw [transpose_apply, hpq i hi k hk, huv i hi k hk] at h
    simp only [c, Units.val_mk0]
    field_simp at h ⊢
    linear_combination h
  refine ⟨fun a ↦ Option.elim a c (fun i ↦ D i), ?_⟩
  rintro (_ | ⟨i, hi⟩) (_ | ⟨j, hj⟩) <;>
    simp only [collapseCompl, transpose_apply, Option.elim]
  · simp
  · rw [hp j hj]; field_simp
  · rw [hp i hi]
  · simpa using hD i j

/-- **Gluing lemma.** If `A[X,Xᶜ] ≠ 0`, then `A` is clean iff both sides of the split `X` are. -/
theorem diagSimilar_transpose_iff_collapseCompl
    (hpq : ∀ i ∈ X, ∀ j ∉ X, A i j = p i * q j) (huv : ∀ i ∈ X, ∀ j ∉ X, A j i = u j * v i)
    (hne : ∃ i ∈ X, ∃ j ∉ X, A i j ≠ 0) :
    DiagSimilar A Aᵀ ↔
      DiagSimilar (A.collapseCompl X p v) (A.collapseCompl X p v)ᵀ ∧
        DiagSimilar (A.collapseCompl Xᶜ u q) (A.collapseCompl Xᶜ u q)ᵀ := by
  refine ⟨fun hA ↦ ⟨collapseCompl_diagSimilar_transpose hA hpq huv hne, ?_⟩,
    fun h ↦ diagSimilar_transpose_of_collapseCompl hpq huv h.1 h.2⟩
  -- a clean matrix has symmetric support, so `A[Xᶜ,X] ≠ 0` as well
  have hne' : ∃ j ∈ Xᶜ, ∃ i ∉ Xᶜ, A j i ≠ 0 := by
    obtain ⟨i, hi, j, hj, hij⟩ := hne
    obtain ⟨D, hD⟩ := diagSimilar_iff_forall_apply.1 hA
    refine ⟨j, Finset.mem_compl.2 hj, i, by simpa using hi, fun h0 ↦ hij ?_⟩
    rw [hD i j, transpose_apply, h0]; ring
  exact collapseCompl_diagSimilar_transpose hA
    (fun j hj i hi ↦ huv i (by simpa using hi) j (Finset.mem_compl.1 hj))
    (fun j hj i hi ↦ hpq i (by simpa using hi) j (Finset.mem_compl.1 hj)) hne'

/-- **Gluing lemma**, irreducible case: an irreducible matrix is clean iff both sides of any
split are. -/
theorem IsIrred.diagSimilar_transpose_iff_collapseCompl (hA : A.IsIrred) (hX : X.Nonempty)
    (hXc : Xᶜ.Nonempty)
    (hpq : ∀ i ∈ X, ∀ j ∉ X, A i j = p i * q j) (huv : ∀ i ∈ X, ∀ j ∉ X, A j i = u j * v i) :
    DiagSimilar A Aᵀ ↔
      DiagSimilar (A.collapseCompl X p v) (A.collapseCompl X p v)ᵀ ∧
        DiagSimilar (A.collapseCompl Xᶜ u q) (A.collapseCompl Xᶜ u q)ᵀ :=
  Matrix.diagSimilar_transpose_iff_collapseCompl hpq huv (hA.exists_ne_zero hX hXc)

end Matrix

end
