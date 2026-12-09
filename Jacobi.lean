/-
Copyright (c) 2026 University of Washington Math AI Lab. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anders Lewis
-/
module

public import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff

/-!
# Jacobi's complementary minor theorem

For a square matrix `M` over a commutative ring, a permutation `σ` of the indices and a nonempty
finset `s`, the determinant of the `s × s` matrix with entries `adjugate M i (σ j)` is
`sign σ * det M ^ (#s - 1)` times the determinant of the `sᶜ × sᶜ` matrix with entries
`M (σ i) j`. Every minor of `adjugate M`, together with a bijection from its rows to its columns,
arises this way, and `σ = 1` gives the principal minors. The principal case with `#s = 2` is the
Desnanot–Jacobi identity, also known as Dodgson condensation or the Lewis Carroll identity.

## Main results

* `Matrix.det_submatrix_adjugate_perm`: Jacobi's complementary minor theorem.
* `Matrix.det_submatrix_adjugate`: Jacobi's complementary minor theorem for principal minors.
* `Matrix.adjugate_mul_adjugate_sub_adjugate_mul_adjugate`: the Desnanot–Jacobi identity for
  two distinct indices of any finite index type.
* `Matrix.det_mul_det_submatrix_succ_comp_castSucc`: the Desnanot–Jacobi identity in Dodgson's
  form, deleting the first and last rows and columns.

## Implementation notes

We first prove the identity multiplied by `det M` (`Matrix.det_mul_det_submatrix_adjugate_perm`),
then cancel `det M` for the generic matrix `Matrix.mvPolynomialX`, as in `Matrix.det_adjugate`.
The non-principal case is the principal argument applied to `M.submatrix σ id`, a variant of the
reduction in [D. Grinberg, *Notes on the combinatorial fundamentals of algebra*,
Exercise 6.56][grinberg2022].

## References

* [D. Grinberg, *Notes on the combinatorial fundamentals of algebra*, Corollaries 7.255
  and 7.256][grinberg2022]
* [C. L. Dodgson, *Condensation of determinants*][dodgson1866]

## Tags

determinant, adjugate, minor, Jacobi, Desnanot, Dodgson condensation
-/

public section

open Equiv Finset

variable {R n : Type*} [CommRing R] [Fintype n] [DecidableEq n]

namespace Matrix

/-- Jacobi's complementary minor theorem multiplied by `det M`. Unlike
`Matrix.det_submatrix_adjugate_perm`, this holds for `s = ∅`. -/
theorem det_mul_det_submatrix_adjugate_perm (M : Matrix n n R) (σ : Perm n) (s : Finset n) :
    M.det * (M.adjugate.submatrix (↑) (σ ∘ (↑)) : Matrix s s R).det =
      σ.sign * M.det ^ #s * (M.submatrix (σ ∘ (↑)) (↑) : Matrix ↥sᶜ ↥sᶜ R).det := by
  set P := of (s.piecewise (M.adjugate.submatrix id σ).row (1 : Matrix n n R).row)
  set Q := of (sᶜ.piecewise (M.submatrix σ id).row (1 : Matrix n n R).row)
  have h : P * M.submatrix σ id = diagonal (fun k ↦ if k ∈ s then M.det else 1) * Q := by
    funext k
    change (P * _).row k = (_ * Q).row k
    rw [row_mul_eq_vecMul_row]
    by_cases hk : k ∈ s <;> ext l <;>
      simp [P, Q, hk, ← row_mul_eq_vecMul_row, submatrix_mul_equiv, adjugate_mul, diagonal_mul]
  have hσ : (σ.sign : R) * σ.sign = 1 := by norm_cast; simp
  apply_fun det at h
  simp only [det_mul, det_permute, det_diagonal, Fintype.prod_ite_mem, prod_const, P, Q,
    det_piecewise_one_eq_submatrix_det, submatrix_submatrix, Function.id_comp] at h
  linear_combination σ.sign * h -
    M.det * (M.adjugate.submatrix (↑) (σ ∘ (↑)) : Matrix s s R).det * hσ

/-- The principal-minor case `σ = 1` of `Matrix.det_mul_det_submatrix_adjugate_perm`. -/
theorem det_mul_det_submatrix_adjugate (M : Matrix n n R) (s : Finset n) :
    M.det * (M.adjugate.submatrix (↑) (↑) : Matrix s s R).det =
      M.det ^ #s * (M.submatrix (↑) (↑) : Matrix ↥sᶜ ↥sᶜ R).det := by
  simpa using det_mul_det_submatrix_adjugate_perm M 1 s

/-- **Jacobi's complementary minor theorem**: the determinant of the `s × s` matrix with entries
`adjugate M i (σ j)` is `sign σ * det M ^ (#s - 1)` times the determinant of the `sᶜ × sᶜ` matrix
with entries `M (σ i) j`. -/
theorem det_submatrix_adjugate_perm (M : Matrix n n R) (σ : Perm n) {s : Finset n}
    (hs : s.Nonempty) :
    (M.adjugate.submatrix (↑) (σ ∘ (↑)) : Matrix s s R).det =
      σ.sign * M.det ^ (#s - 1) * (M.submatrix (σ ∘ (↑)) (↑) : Matrix ↥sᶜ ↥sᶜ R).det := by
  let A := mvPolynomialX n n ℤ
  suffices (A.adjugate.submatrix (↑) (σ ∘ (↑)) : Matrix s s _).det =
      σ.sign * A.det ^ (#s - 1) * (A.submatrix (σ ∘ (↑)) (↑) : Matrix ↥sᶜ ↥sᶜ _).det by
    rw [← mvPolynomialX_mapMatrix_aeval ℤ M, ← AlgHom.map_adjugate]
    simpa [AlgHom.map_det, ← submatrix_map] using
      congrArg (MvPolynomial.aeval fun p : n × n ↦ M p.1 p.2) this
  refine mul_left_cancel₀ (det_mvPolynomialX_ne_zero n ℤ) ?_
  rw [det_mul_det_submatrix_adjugate_perm, ← mul_assoc, mul_left_comm, ← pow_succ',
    Nat.sub_add_cancel hs.card_pos]

/-- The principal-minor case `σ = 1` of `Matrix.det_submatrix_adjugate_perm`. Taking `s = univ`
recovers `Matrix.det_adjugate` when `n` is nonempty. -/
theorem det_submatrix_adjugate (M : Matrix n n R) {s : Finset n} (hs : s.Nonempty) :
    (M.adjugate.submatrix (↑) (↑) : Matrix s s R).det =
      M.det ^ (#s - 1) * (M.submatrix (↑) (↑) : Matrix ↥sᶜ ↥sᶜ R).det := by
  simpa using det_submatrix_adjugate_perm M 1 hs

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
