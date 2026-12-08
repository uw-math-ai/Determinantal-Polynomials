/-
Copyright (c) 2026 University of Washington Math AI Lab. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anders Lewis
-/
module

public import Mathlib.LinearAlgebra.Matrix.Adjugate
public import Mathlib.LinearAlgebra.Matrix.Block
public import Mathlib.RingTheory.MvPolynomial.Basic

/-!
# The Desnanot–Jacobi identity

This file proves the Desnanot–Jacobi identity (also called the Lewis Carroll identity, or
Dodgson condensation). Write `M[I, J]` for the submatrix of `M` keeping rows `I` and columns `J`.

## Main results

* `Matrix.adjugate_mul_adjugate_sub_adjugate_mul_adjugate`: for `i ≠ j` in any finite index type,
  `adj(M)ᵢᵢ adj(M)ⱼⱼ - adj(M)ᵢⱼ adj(M)ⱼᵢ = det M · det M[{i,j}ᶜ, {i,j}ᶜ]`. The adjugate form needs
  no signs.
* `Matrix.det_mul_det_submatrix_succAbove_comp_succAbove`: the same identity on `Fin (n + 2)` in
  terms of minors, deleting `i` and `i' = i.succAbove j`:
  `det M · det M[{i,i'}ᶜ, {i,i'}ᶜ] =
    det M[{i}ᶜ, {i}ᶜ] · det M[{i'}ᶜ, {i'}ᶜ] - det M[{i}ᶜ, {i'}ᶜ] · det M[{i'}ᶜ, {i}ᶜ]`.
* `Matrix.det_mul_det_submatrix_succ_comp_castSucc`: Dodgson's form, deleting the first and last
  rows and columns.

## Proof outline

Let `C` be the identity matrix with columns `i` and `j` replaced by those of `adjugate M`, and let
`S = {k // k ≠ i ∧ k ≠ j}`. Both `C` and `M * C` are block triangular with respect to `S`, so
`det C = adj(M)ᵢᵢ adj(M)ⱼⱼ - adj(M)ᵢⱼ adj(M)ⱼᵢ` and `det (M * C) = (det M)² · det M[S, S]`.
This gives the identity multiplied by `det M`. We cancel `det M` for the generic matrix
`mvPolynomialX n n ℤ`, whose determinant is a nonzero element of a domain, and then specialize.

The block triangular steps use `Matrix.twoBlockTriangular_det`, which splits the index type by a
predicate without reindexing. Its blocks are `toSquareBlockProp`s, which are definitionally
`submatrix (↑) (↑)`.
-/

public section

variable {R n : Type*} [CommRing R] [Fintype n] [DecidableEq n]

namespace Matrix

/-- The determinant of the block of `N` on a two-element set `{i, j}`, given as a predicate. -/
theorem det_toSquareBlockProp_pair (N : Matrix n n R) {i j : n}
    (hij : i ≠ j) {p : n → Prop} [DecidablePred p] (hp : ∀ x, p x ↔ x = i ∨ x = j) :
    (N.toSquareBlockProp p).det = N i i * N j j - N i j * N j i := by
  have hl : [i, j].Nodup := by simpa
  let e := (hl.getEquiv [i, j]).trans (Equiv.subtypeEquivRight (q := p) fun x ↦ by simp [hp])
  rw [← det_submatrix_equiv_self e]
  exact det_fin_two _

/-- The identity matrix with columns `i` and `j` replaced by those of `adjugate M`. -/
private def adjugateCols (M : Matrix n n R) (i j : n) : Matrix n n R :=
  ((1 : Matrix n n R).updateCol i fun k ↦ M.adjugate k i).updateCol j fun k ↦ M.adjugate k j

/-- The complementary block of `adjugateCols` is the identity. -/
private theorem adjugateCols_toSquareBlockProp_compl (M : Matrix n n R) (i j : n) :
    (adjugateCols M i j).toSquareBlockProp (fun k ↦ k ≠ i ∧ k ≠ j) = 1 := by
  ext ⟨a, ha⟩ ⟨b, hb⟩
  simp [adjugateCols, toSquareBlockProp_def, updateCol_apply, hb.1, hb.2, one_apply]

/-- The columns of `adjugateCols M i j` outside `{i, j}` are standard basis vectors, so its
determinant is that of the `{i, j}` block. -/
private theorem det_adjugateCols (M : Matrix n n R) {i j : n} (hij : i ≠ j) :
    (adjugateCols M i j).det =
      M.adjugate i i * M.adjugate j j - M.adjugate i j * M.adjugate j i := by
  rw [twoBlockTriangular_det _ (fun k ↦ k ≠ i ∧ k ≠ j),
    det_toSquareBlockProp_pair _ hij (p := fun k ↦ ¬(k ≠ i ∧ k ≠ j)) fun _ ↦ by tauto]
  · -- the complementary block is the identity
    simp only [adjugateCols_toSquareBlockProp_compl, det_one, one_mul]
    simp [adjugateCols, hij]
  · -- block triangularity
    intro k hk l hl
    have hkl : k ≠ l := by rintro rfl; exact hk hl
    simp [adjugateCols, hl.1, hl.2, hkl]

/-- By `mul_adjugate`, columns `i` and `j` of `M * adjugateCols M i j` are `det M • eᵢ` and
`det M • eⱼ`; the other columns are those of `M`. -/
private theorem mul_adjugateCols_apply (M : Matrix n n R) (i j k l : n) :
    (M * adjugateCols M i j) k l =
      if l = i ∨ l = j then (M.det • (1 : Matrix n n R)) k l else M k l := by
  have hv (c : n) : (M *ᵥ fun k ↦ M.adjugate k c) k = (M.det • (1 : Matrix n n R)) k c := by
    rw [← mul_adjugate]; rfl
  simp only [adjugateCols, mul_updateCol, mul_one, updateCol_apply, hv]
  split_ifs <;> subst_vars <;> tauto

/-- `M * adjugateCols M i j` is block triangular, with blocks `M` on `{k // k ≠ i ∧ k ≠ j}` and
`det M • 1` on `{i, j}`. -/
private theorem det_mul_adjugateCols (M : Matrix n n R) {i j : n} (hij : i ≠ j) :
    (M * adjugateCols M i j).det =
      M.det ^ 2 * (M.submatrix ((↑) : {k // k ≠ i ∧ k ≠ j} → n) (↑)).det := by
  rw [twoBlockTriangular_det' _ (fun k ↦ k ≠ i ∧ k ≠ j),
    det_toSquareBlockProp_pair _ hij (p := fun k ↦ ¬(k ≠ i ∧ k ≠ j)) fun _ ↦ by tauto]
  · have h : (M * adjugateCols M i j).toSquareBlockProp (fun k ↦ k ≠ i ∧ k ≠ j) =
        M.submatrix (↑) (↑) := by
      ext ⟨a, ha⟩ ⟨b, hb⟩
      simp [toSquareBlockProp_def, mul_adjugateCols_apply, hb.1, hb.2]
    simp [h, mul_adjugateCols_apply, hij, hij.symm, pow_two, mul_comm]
  · -- block triangularity
    intro k hk l hl
    have hkl : k ≠ l := by rintro rfl; exact hl hk
    simp only [ne_eq, not_and_or, not_not] at hl
    simp [mul_adjugateCols_apply, hl, hkl]

/-- The Desnanot–Jacobi identity multiplied through by `det M`. -/
private theorem det_mul_adjugate_mul_adjugate_sub_adjugate_mul_adjugate (M : Matrix n n R)
    {i j : n} (hij : i ≠ j) :
    M.det * (M.adjugate i i * M.adjugate j j - M.adjugate i j * M.adjugate j i) =
      M.det * (M.det * (M.submatrix ((↑) : {k // k ≠ i ∧ k ≠ j} → n) (↑)).det) := by
  rw [← det_adjugateCols M hij, ← det_mul, det_mul_adjugateCols M hij, pow_two, mul_assoc]

/-- The **Desnanot–Jacobi identity** (Dodgson condensation), in adjugate form:
`adj(M)ᵢᵢ adj(M)ⱼⱼ - adj(M)ᵢⱼ adj(M)ⱼᵢ = det M · det M[{i,j}ᶜ, {i,j}ᶜ]`. This is a two-index
analogue of `Matrix.det_eq_sum_mul_adjugate_row`. -/
theorem adjugate_mul_adjugate_sub_adjugate_mul_adjugate (M : Matrix n n R) {i j : n}
    (hij : i ≠ j) :
    M.adjugate i i * M.adjugate j j - M.adjugate i j * M.adjugate j i =
      M.det * (M.submatrix ((↑) : {k // k ≠ i ∧ k ≠ j} → n) (↑)).det := by
  let A := mvPolynomialX n n ℤ
  suffices A.adjugate i i * A.adjugate j j - A.adjugate i j * A.adjugate j i =
      A.det * (A.submatrix ((↑) : {k // k ≠ i ∧ k ≠ j} → n) (↑)).det by
    let f := MvPolynomial.aeval (R := ℤ) fun p : n × n ↦ M p.1 p.2
    have hA : f.mapMatrix A = M := mvPolynomialX_mapMatrix_aeval ℤ M
    have h := congrArg f this
    simp only [map_sub, map_mul, AlgHom.map_det] at h
    -- what remains differs from the goal only by unfolding `f.mapMatrix`
    rwa [← hA, ← AlgHom.map_adjugate]
  exact mul_left_cancel₀ (det_mvPolynomialX_ne_zero n ℤ)
    (det_mul_adjugate_mul_adjugate_sub_adjugate_mul_adjugate A hij)

/-! ### Specialization to `Fin`

On `Fin (m + 2)`, `i.succAbove ∘ j.succAbove : Fin m → Fin (m + 2)` enumerates the indices other
than `i` and `i.succAbove j`. By `adjugate_fin_succ_eq_det_submatrix`, each adjugate entry is a
minor times a sign, and the signs cancel in pairs. -/

section Fin

variable {m : ℕ}

/-- `i.succAbove ∘ j.succAbove` as an equivalence onto the indices other than `i` and
`i.succAbove j`. -/
private noncomputable def finSuccAboveSuccAboveEquiv (i : Fin (m + 2)) (j : Fin (m + 1)) :
    Fin m ≃ {k // k ≠ i ∧ k ≠ i.succAbove j} :=
  Equiv.ofBijective
    (fun x ↦ ⟨i.succAbove (j.succAbove x), Fin.succAbove_ne i _,
      Fin.succAbove_right_injective.ne (Fin.succAbove_ne j x)⟩) <| by
    constructor
    · -- injective, since `succAbove` is injective
      intro x y hxy
      simpa using hxy
    · -- surjective: write `k = i.succAbove k'`, then `k' = j.succAbove x` since `k' ≠ j`
      rintro ⟨k, hki, hkj⟩
      obtain ⟨k', rfl⟩ := Fin.exists_succAbove_eq hki
      have hk'j : k' ≠ j := ne_of_apply_ne i.succAbove hkj
      obtain ⟨x, rfl⟩ := Fin.exists_succAbove_eq hk'j
      exact ⟨x, rfl⟩

/-- Deleting `i` and `i.succAbove j` via `succAbove` or via a subtype gives the same minor. -/
private theorem det_submatrix_succAbove_comp_succAbove
    (M : Matrix (Fin (m + 2)) (Fin (m + 2)) R) (i : Fin (m + 2)) (j : Fin (m + 1)) :
    (M.submatrix (i.succAbove ∘ j.succAbove) (i.succAbove ∘ j.succAbove)).det =
      (M.submatrix ((↑) : {k // k ≠ i ∧ k ≠ i.succAbove j} → _) (↑)).det := by
  rw [← det_submatrix_equiv_self (finSuccAboveSuccAboveEquiv i j)]
  rfl

/-- The **Desnanot–Jacobi identity** on `Fin (m + 2)`, deleting rows and columns `i` and
`i' = i.succAbove j`. -/
theorem det_mul_det_submatrix_succAbove_comp_succAbove
    (M : Matrix (Fin (m + 2)) (Fin (m + 2)) R) (i : Fin (m + 2)) (j : Fin (m + 1)) :
    M.det * (M.submatrix (i.succAbove ∘ j.succAbove) (i.succAbove ∘ j.succAbove)).det =
      (M.submatrix i.succAbove i.succAbove).det *
          (M.submatrix (i.succAbove j).succAbove (i.succAbove j).succAbove).det -
        (M.submatrix i.succAbove (i.succAbove j).succAbove).det *
          (M.submatrix (i.succAbove j).succAbove i.succAbove).det := by
  rw [det_submatrix_succAbove_comp_succAbove,
    ← adjugate_mul_adjugate_sub_adjugate_mul_adjugate M (Fin.succAbove_ne i j).symm]
  -- each adjugate entry is a minor times a sign, and the signs cancel in pairs
  simp only [adjugate_fin_succ_eq_det_submatrix]
  ring_nf
  simp

/-- The **Desnanot–Jacobi identity** in Dodgson's form, deleting the first and last rows and
columns: `det M · det M_interior = det M_NW · det M_SE - det M_NE · det M_SW`, where, e.g., `M_NW`
deletes the first row and column. -/
theorem det_mul_det_submatrix_succ_comp_castSucc (M : Matrix (Fin (m + 2)) (Fin (m + 2)) R) :
    M.det * (M.submatrix (Fin.succ ∘ Fin.castSucc) (Fin.succ ∘ Fin.castSucc)).det =
      (M.submatrix Fin.succ Fin.succ).det * (M.submatrix Fin.castSucc Fin.castSucc).det -
        (M.submatrix Fin.succ Fin.castSucc).det * (M.submatrix Fin.castSucc Fin.succ).det := by
  simpa using
    det_mul_det_submatrix_succAbove_comp_succAbove M 0 (Fin.last m)

end Fin

end Matrix

end
