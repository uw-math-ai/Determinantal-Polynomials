/-
Copyright (c) 2026 University of Washington Math AI Lab. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anders Lewis
-/
module

public import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff

/-!
# Jacobi's complementary minor theorem

For a square matrix `M` over a commutative ring and a nonempty finset `s` of indices, the
principal minor of `adjugate M` on `s` is `det M ^ (#s - 1)` times the principal minor of `M`
on `sᶜ`. The case `#s = 2` is the Desnanot–Jacobi identity, also known as Dodgson condensation
or the Lewis Carroll identity.

## Main results

* `Matrix.det_submatrix_adjugate`: Jacobi's complementary minor theorem for principal minors.
* `Matrix.adjugate_mul_adjugate_sub_adjugate_mul_adjugate`: the Desnanot–Jacobi identity for
  two distinct indices of any finite index type.
* `Matrix.det_mul_det_submatrix_succ_comp_castSucc`: the Desnanot–Jacobi identity in Dodgson's
  form, deleting the first and last rows and columns.

## Implementation notes

We first prove the identity multiplied by `det M` (`Matrix.det_mul_det_submatrix_adjugate`),
then cancel `det M` for the generic matrix `Matrix.mvPolynomialX`, as in `Matrix.det_adjugate`.

## References

* [R. A. Horn and C. R. Johnson, *Matrix Analysis*][hornjohnson2013]
* [C. L. Dodgson, *Condensation of determinants*][dodgson1866]

## Tags

determinant, adjugate, minor, Jacobi, Desnanot, Dodgson condensation
-/

public section

open Finset

variable {R n : Type*} [CommRing R] [Fintype n] [DecidableEq n]

namespace Matrix

/-- Jacobi's complementary minor theorem multiplied by `det M`. Unlike
`Matrix.det_submatrix_adjugate`, this holds for `s = ∅`. -/
theorem det_mul_det_submatrix_adjugate (M : Matrix n n R) (s : Finset n) :
    M.det * (M.adjugate.submatrix (↑) (↑) : Matrix s s R).det =
      M.det ^ #s * (M.submatrix (↑) (↑) : Matrix ↥sᶜ ↥sᶜ R).det := by
  set P := of (s.piecewise M.adjugate.row (1 : Matrix n n R).row)
  set Q := of (sᶜ.piecewise M.row (1 : Matrix n n R).row)
  have h : P * M = diagonal (fun k ↦ if k ∈ s then M.det else 1) * Q := by
    ext k l
    rw [diagonal_mul]
    by_cases hk : k ∈ s
    · simp only [P, mul_apply, of_apply, row, Finset.piecewise, hk, ite_true]
      rw [← mul_apply, adjugate_mul]
      simp [Q, hk]
    · simp only [P, mul_apply, of_apply, row, Finset.piecewise, hk, ite_false]
      rw [← mul_apply, one_mul]
      simp [Q, hk]
  calc M.det * (M.adjugate.submatrix (↑) (↑) : Matrix s s R).det
      = (P * M).det := by rw [det_mul, det_piecewise_one_eq_submatrix_det, mul_comm]
    _ = M.det ^ #s * Q.det := by
      rw [h, det_mul, det_diagonal, Fintype.prod_ite_mem, prod_const]
    _ = M.det ^ #s * (M.submatrix (↑) (↑) : Matrix ↥sᶜ ↥sᶜ R).det := by
      rw [det_piecewise_one_eq_submatrix_det]

/-- **Jacobi's complementary minor theorem** for principal minors. Taking `s = univ` recovers
`Matrix.det_adjugate`. -/
theorem det_submatrix_adjugate (M : Matrix n n R) {s : Finset n} (hs : s.Nonempty) :
    (M.adjugate.submatrix (↑) (↑) : Matrix s s R).det =
      M.det ^ (#s - 1) * (M.submatrix (↑) (↑) : Matrix ↥sᶜ ↥sᶜ R).det := by
  let A := mvPolynomialX n n ℤ
  suffices (A.adjugate.submatrix (↑) (↑) : Matrix s s _).det =
      A.det ^ (#s - 1) * (A.submatrix (↑) (↑) : Matrix ↥sᶜ ↥sᶜ _).det by
    rw [← mvPolynomialX_mapMatrix_aeval ℤ M, ← AlgHom.map_adjugate]
    simpa [AlgHom.map_det, ← submatrix_map] using
      congrArg (MvPolynomial.aeval fun p : n × n ↦ M p.1 p.2) this
  refine mul_left_cancel₀ (det_mvPolynomialX_ne_zero n ℤ) ?_
  rw [det_mul_det_submatrix_adjugate, ← mul_assoc, ← pow_succ', Nat.sub_add_cancel hs.card_pos]

/-- The **Desnanot–Jacobi identity**, the case `s = {i, j}` of `Matrix.det_submatrix_adjugate`. -/
theorem adjugate_mul_adjugate_sub_adjugate_mul_adjugate (M : Matrix n n R) {i j : n} (hij : i ≠ j) :
    M.adjugate i i * M.adjugate j j - M.adjugate i j * M.adjugate j i =
      M.det * (M.submatrix ((↑) : ↥({i, j} : Finset n)ᶜ → n) (↑)).det := by
  have hinj : Function.Injective ![i, j] := by simpa [Fin.cons_injective_iff] using hij
  let e : Fin 2 ≃ ({i, j} : Finset n) :=
    (Equiv.ofInjective _ hinj).trans (Equiv.subtypeEquivRight fun _ ↦ by simp [eq_comm, or_comm])
  have h2 : (M.adjugate.submatrix (↑) (↑) : Matrix ({i, j} : Finset n) _ R).det =
      M.adjugate i i * M.adjugate j j - M.adjugate i j * M.adjugate j i := by
    rw [← det_submatrix_equiv_self e, det_fin_two]
    simp [e]
  rw [← h2, det_submatrix_adjugate M (insert_nonempty i {j}), card_pair hij,
    Nat.add_one_sub_one, pow_one]

/-- The **Desnanot–Jacobi identity** in Dodgson's form, deleting the first and last rows and
columns of a matrix indexed by `Fin (m + 2)`. -/
theorem det_mul_det_submatrix_succ_comp_castSucc {m : ℕ}
    (M : Matrix (Fin (m + 2)) (Fin (m + 2)) R) :
    M.det * (M.submatrix (Fin.succ ∘ Fin.castSucc) (Fin.succ ∘ Fin.castSucc)).det =
      (M.submatrix Fin.succ Fin.succ).det * (M.submatrix Fin.castSucc Fin.castSucc).det -
        (M.submatrix Fin.succ Fin.castSucc).det * (M.submatrix Fin.castSucc Fin.succ).det := by
  have h0 : (0 : Fin (m + 2)) ≠ Fin.last (m + 1) := Fin.last_pos.ne
  have hs : #({0, Fin.last (m + 1)} : Finset (Fin (m + 2)))ᶜ = m := by simp [card_compl]
  let e := orderIsoOfFin _ hs
  have he : (Subtype.val ∘ e : Fin m → Fin (m + 2)) = Fin.succ ∘ Fin.castSucc :=
    (orderEmbOfFin_unique hs (fun x ↦ by simp [Fin.ext_iff, x.isLt.ne])
      (Fin.strictMono_succ.comp Fin.strictMono_castSucc)).symm
  have h := adjugate_mul_adjugate_sub_adjugate_mul_adjugate M h0
  rw [← det_submatrix_equiv_self e.toEquiv, submatrix_submatrix, OrderIso.coe_toEquiv, he] at h
  simp only [adjugate_fin_succ_eq_det_submatrix] at h
  simpa [mul_mul_mul_comm, ← mul_pow, mul_comm] using h.symm

end Matrix
