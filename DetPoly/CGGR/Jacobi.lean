/-
Copyright (c) 2026 University of Washington Math AI Lab. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anders Lewis, Claude
-/
module

public import DetPoly.Basic

/-!
# Jacobi's complementary minor theorem (`Finset` version)

For a nonempty `S : Finset n`, `det (adj(M)[S, S]) = (det M)^(|S| - 1) · det M[Sᶜ, Sᶜ]`
(`Matrix.det_adjugate_principalSubmatrix`), over any commutative ring. CGGR use it for Lemma 2.1.

This is a port of `Matrix.det_principalSubmatrix_adjugate` from `DetPoly/DesnanotJacobi.lean` on
the branch `anders-jacobi` (Anders Lewis). That branch changes `Matrix.principalSubmatrix` to take
a `Set`; CGGR index principal submatrices by `Finset`, so the proof is restated here for `Finset`.
The declaration names differ from the branch's, so the two can coexist.

## Proof outline

Let `C` be the identity with the columns in `S` replaced by those of `adjugate M`. Both `C` and
`M * C` are block triangular with respect to `S`, so
* `det C = det (adj(M)[S, S])`, and
* `det (M * C) = (det M)^|S| · det M[Sᶜ, Sᶜ]`, since the columns of `M * C` in `S` are those of
  `M * adjugate M = det M • 1`.

Hence `det M · det (adj(M)[S, S]) = (det M)^|S| · det M[Sᶜ, Sᶜ]` over any commutative ring. To
cancel `det M`, prove the identity for the generic matrix `mvPolynomialX n n ℤ` (whose determinant
is nonzero in an integral domain) and specialize.
-/

@[expose] public section

variable {R n : Type*} [CommRing R] [Fintype n] [DecidableEq n]

namespace Matrix

/-- The identity matrix with the columns in `S` replaced by those of `adjugate M`. -/
private def jacobiCols (M : Matrix n n R) (S : Finset n) : Matrix n n R :=
  of fun k l ↦ if l ∈ S then M.adjugate k l else (1 : Matrix n n R) k l

/-- The block of `M` on `{a // a ∉ S}` has the determinant of the principal submatrix on `Sᶜ`. -/
private theorem det_toSquareBlockProp_not_mem (M : Matrix n n R) (S : Finset n) :
    (M.toSquareBlockProp fun i ↦ ¬i ∈ S).det = (M.principalSubmatrix Sᶜ).det := by
  let e : {a // a ∈ Sᶜ} ≃ {a // ¬a ∈ S} := Equiv.subtypeEquivRight fun _ ↦ Finset.mem_compl
  rw [← det_submatrix_equiv_self e]
  rfl

/-- The columns of `jacobiCols M S` outside `S` are standard basis vectors, so its determinant
is that of its block on `S`, which is `adj(M)[S, S]`. -/
private theorem det_jacobiCols (M : Matrix n n R) (S : Finset n) :
    (jacobiCols M S).det = (M.adjugate.principalSubmatrix S).det := by
  rw [twoBlockTriangular_det' _ (· ∈ S), det_principalSubmatrix]
  · have h1 : (jacobiCols M S).toSquareBlockProp (· ∈ S) =
        M.adjugate.toSquareBlockProp (· ∈ S) := by
      ext a b
      simp [jacobiCols, toSquareBlockProp_def]
    have h2 : (jacobiCols M S).toSquareBlockProp (fun i ↦ ¬i ∈ S) = 1 := by
      ext ⟨a, ha⟩ ⟨b, hb⟩
      simp [jacobiCols, toSquareBlockProp_def, hb, one_apply]
    rw [h1, h2, det_one, mul_one]
  · intro k hk l hl
    have hkl : k ≠ l := by rintro rfl; exact hl hk
    simp [jacobiCols, hl, hkl]

/-- The columns of `M * jacobiCols M S` in `S` are those of `M * adjugate M = det M • 1`, and the
other columns are those of `M`. -/
private theorem mul_jacobiCols_apply (M : Matrix n n R) (S : Finset n) (k l : n) :
    (M * jacobiCols M S) k l = if l ∈ S then (M.det • (1 : Matrix n n R)) k l else M k l := by
  split_ifs with hl
  · rw [← mul_adjugate]
    simp [mul_apply, jacobiCols, hl]
  · conv_rhs => rw [← mul_one M]
    simp [mul_apply, jacobiCols, hl]

/-- `M * jacobiCols M S` is block triangular, with blocks `det M • 1` on `S` and `M[Sᶜ, Sᶜ]` on
`Sᶜ`. -/
private theorem det_mul_jacobiCols (M : Matrix n n R) (S : Finset n) :
    (M * jacobiCols M S).det = M.det ^ S.card * (M.principalSubmatrix Sᶜ).det := by
  rw [twoBlockTriangular_det _ (· ∈ S), ← det_principalSubmatrix, ← det_toSquareBlockProp_not_mem]
  · have h1 : (M * jacobiCols M S).principalSubmatrix S = M.det • 1 := by
      ext a b
      simp [mul_jacobiCols_apply, one_apply]
    have h2 : (M * jacobiCols M S).toSquareBlockProp (fun i ↦ ¬i ∈ S) =
        M.toSquareBlockProp fun i ↦ ¬i ∈ S := by
      ext ⟨a, ha⟩ ⟨b, hb⟩
      simp [toSquareBlockProp_def, mul_jacobiCols_apply, hb]
    rw [h1, h2, det_smul, det_one, mul_one, Fintype.card_coe]
  · intro k hk l hl
    have hkl : k ≠ l := by rintro rfl; exact hk hl
    simp [mul_jacobiCols_apply, hl, hkl]

/-- Jacobi's complementary minor theorem multiplied through by `det M`:
`det M · det (adj(M)[S, S]) = (det M)^|S| · det M[Sᶜ, Sᶜ]`. Unlike
`det_adjugate_principalSubmatrix`, this also holds for `S = ∅`. -/
theorem det_mul_det_adjugate_principalSubmatrix (M : Matrix n n R) (S : Finset n) :
    M.det * (M.adjugate.principalSubmatrix S).det =
      M.det ^ S.card * (M.principalSubmatrix Sᶜ).det := by
  rw [← det_jacobiCols, ← det_mul, det_mul_jacobiCols]

/-- **Jacobi's complementary minor identity**, principal case: for nonempty `S`,
`det (adj(M)[S, S]) = (det M)^(|S| - 1) · det M[Sᶜ, Sᶜ]`. (It fails for `S = ∅`, since
`0 - 1 = 0` in `ℕ`.) -/
theorem det_adjugate_principalSubmatrix (M : Matrix n n R) {S : Finset n} (hS : S.Nonempty) :
    (M.adjugate.principalSubmatrix S).det =
      M.det ^ (S.card - 1) * (M.principalSubmatrix Sᶜ).det := by
  let A := mvPolynomialX n n ℤ
  suffices (A.adjugate.principalSubmatrix S).det =
      A.det ^ (S.card - 1) * (A.principalSubmatrix Sᶜ).det by
    let f := MvPolynomial.aeval (R := ℤ) fun p : n × n ↦ M p.1 p.2
    have h := congrArg f this
    rw [← mvPolynomialX_mapMatrix_aeval ℤ M, ← AlgHom.map_adjugate]
    simpa [AlgHom.map_det, AlgHom.mapMatrix_apply, submatrix_map] using h
  apply mul_left_cancel₀ (det_mvPolynomialX_ne_zero n ℤ)
  rw [det_mul_det_adjugate_principalSubmatrix, ← mul_assoc, ← pow_succ',
    Nat.sub_add_cancel hS.card_pos]

end Matrix

end
