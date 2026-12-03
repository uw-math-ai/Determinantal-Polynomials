/-
Copyright (c) 2026 University of Washington Math AI Lab. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import DetPoly.CGGR.Definitions

/-!
# Principal minor equivalence (CGGR, step 1)

* `principalMinorEquivalent_iff_detpoly_eq`: principal minor equivalence is equality of the
  determinantal polynomials `f_A = det(diag(x) + A)`, the language of the Al Ahmadieh part of
  this repository.
* `principalMinorEquivalent_cutTranspose`: CGGR Lemma 2.12 (Al Ahmadieh, Lemma 4.5). It holds for
  every factorization and needs no irreducibility.
* `CutTransposeEquivalentVia.principalMinorEquivalent`: the easy direction of CGGR Theorem 1.1.

Supporting results:

* `det_add_diagonal_eq_sum`: `det (M + diagonal d) = ∑_T det M[T] ∏_{i ∉ T} dᵢ`, from which
  `detpoly_eq_sum` and `coeff_detpoly_compl` follow.
* `PrincipalMinorEquivalent.principalSubmatrix`: principal minor equivalence restricts to
  principal submatrices.
* `principalSubmatrix_cutTranspose` (CGGR Observation 3.7) and `cutTranspose_map`: cut-transposing
  commutes with restriction to principal submatrices and with ring homomorphisms, as literal
  equalities with restricted (resp. mapped) factors.
* `det_cutTranspose`: `det ct_X(A) = det A`. When `A[X]` is invertible, the Schur complements of
  `A[X]` in `A` and in `ct_X(A)` are transposes of each other. The general case perturbs `A[X]`
  to `A[X] + t • 1` over `R[t]` and inverts the monic polynomial `det (A[X] + t • 1)`.
-/

@[expose] public section

namespace Matrix

variable {R 𝔽 n : Type*} [Fintype n] [DecidableEq n]

section CommRing

variable [CommRing R] {A B C : Matrix n n R}

/-- The principal minor expansion `det (M + diagonal d) = ∑_T det M[T] ∏_{i ∉ T} dᵢ`. -/
theorem det_add_diagonal_eq_sum (M : Matrix n n R) (d : n → R) :
    (M + diagonal d).det = ∑ T : Finset n, (M.principalSubmatrix T).det * ∏ i ∈ Tᶜ, d i := by
  let D := (detRowAlternating : (n → R) [⋀^n]→ₗ[R] R)
  change D ((fun i ↦ M i) + fun i ↦ diagonal d i) = _
  rw [D.map_add_univ]
  refine Finset.sum_congr rfl fun T _ ↦ ?_
  have hT : T.piecewise (fun i ↦ M i) (fun i ↦ diagonal d i) =
      fun i ↦ (if i ∈ T then 1 else d i) • T.piecewise M.row (1 : Matrix n n R).row i := by
    funext i j
    by_cases hi : i ∈ T
    · simp [Finset.piecewise, hi, row]
    · rcases eq_or_ne i j with rfl | hij <;> simp [Finset.piecewise, diagonal, row, *]
  rw [hT, D.map_smul_univ, smul_eq_mul, mul_comm]
  congr 1
  · exact det_piecewise_one_eq_submatrix_det M T
  · rw [← Finset.univ_inter Tᶜ, ← Finset.prod_ite_mem]
    simp_rw [Finset.mem_compl, ite_not]

omit [Fintype n] in
/-- A principal minor of a principal submatrix is a principal minor. -/
theorem det_principalSubmatrix_principalSubmatrix (M : Matrix n n R) (S : Finset n)
    (T : Finset S) :
    ((M.principalSubmatrix S).principalSubmatrix T).det =
      (M.principalSubmatrix (T.map (Function.Embedding.subtype _))).det := by
  rw [← det_submatrix_equiv_self (Finset.equivMap (Function.Embedding.subtype _) T)]
  rfl

namespace PrincipalMinorEquivalent

omit [Fintype n] in
@[refl]
theorem refl (A : Matrix n n R) : A.PrincipalMinorEquivalent A := fun _ ↦ rfl

omit [Fintype n] in
@[symm]
theorem symm (h : A.PrincipalMinorEquivalent B) : B.PrincipalMinorEquivalent A :=
  fun S ↦ (h S).symm

omit [Fintype n] in
@[trans]
theorem trans (h₁ : A.PrincipalMinorEquivalent B) (h₂ : B.PrincipalMinorEquivalent C) :
    A.PrincipalMinorEquivalent C :=
  fun S ↦ (h₁ S).trans (h₂ S)

omit [Fintype n] in
/-- Principal minor equivalence restricts to principal submatrices. -/
theorem principalSubmatrix (h : A.PrincipalMinorEquivalent B) (S : Finset n) :
    (A.principalSubmatrix S).PrincipalMinorEquivalent (B.principalSubmatrix S) := fun T ↦ by
  rw [det_principalSubmatrix_principalSubmatrix, det_principalSubmatrix_principalSubmatrix, h]

omit [Fintype n] in
/-- Principal minor equivalence is preserved by ring homomorphisms. -/
theorem map {S : Type*} [CommRing S] (f : R →+* S) (h : A.PrincipalMinorEquivalent B) :
    (A.map f).PrincipalMinorEquivalent (B.map f) := by
  intro T
  have key (M : Matrix n n R) :
      ((M.map f).principalSubmatrix T).det = f (M.principalSubmatrix T).det := by
    rw [RingHom.map_det]; rfl
  rw [key, key, h T]

/-- The principal minor at `S = univ` is the determinant. -/
theorem det_eq (h : A.PrincipalMinorEquivalent B) : A.det = B.det := by
  have key (M : Matrix n n R) : (M.principalSubmatrix Finset.univ).det = M.det :=
    det_submatrix_equiv_self (Equiv.subtypeUnivEquiv Finset.mem_univ) M
  rw [← key A, ← key B, h]

omit [Fintype n] in
/-- Adding the same diagonal matrix preserves principal minor equivalence, since
`det (A + D)[S] = ∑_{T ⊆ S} det A[T] ∏_{i ∈ S \ T} dᵢ`. -/
theorem add_diagonal (h : A.PrincipalMinorEquivalent B) (d : n → R) :
    (A + diagonal d).PrincipalMinorEquivalent (B + diagonal d) := by
  intro S
  have hS (M : Matrix n n R) : (M + diagonal d).principalSubmatrix S =
      M.principalSubmatrix S + diagonal fun i : S ↦ d i := by
    ext i j
    simp only [submatrix_apply, add_apply, diagonal_apply, Subtype.val_inj]
  rw [hS, hS, det_add_diagonal_eq_sum, det_add_diagonal_eq_sum]
  exact Finset.sum_congr rfl fun T _ ↦ by rw [h.principalSubmatrix S T]

end PrincipalMinorEquivalent

/-- The determinantal polynomial as a sum of principal minors:
`f_A = ∑_S det A[S] ∏_{i ∉ S} xᵢ`. -/
theorem detpoly_eq_sum (A : Matrix n n R) :
    A.detpoly = ∑ S : Finset n,
      MvPolynomial.C (A.principalSubmatrix S).det * ∏ i ∈ Sᶜ, MvPolynomial.X i := by
  rw [detpoly, mvCharmatrix, add_comm, det_add_diagonal_eq_sum]
  refine Finset.sum_congr rfl fun S _ ↦ ?_
  rw [RingHom.map_det]
  rfl

/-- The coefficient of `∏_{i ∉ S} xᵢ` in `f_A` is the principal minor `det A[S]`. -/
theorem coeff_detpoly_compl (A : Matrix n n R) (S : Finset n) :
    A.detpoly.coeff (∑ i ∈ Sᶜ, Finsupp.single i 1) = (A.principalSubmatrix S).det := by
  have hX (T : Finset n) : ∏ i ∈ T, (MvPolynomial.X i : MvPolynomial n R) =
      MvPolynomial.monomial (∑ i ∈ T, Finsupp.single i 1) 1 := by
    rw [MvPolynomial.monomial_sum_index, map_one, one_mul]
    rfl
  have hinj {T U : Finset n} (h : ∑ i ∈ T, Finsupp.single i 1 = ∑ i ∈ U, Finsupp.single i 1) :
      T = U := by
    ext j
    have := DFunLike.congr_fun h j
    simp only [Finsupp.finsetSum_apply, Finsupp.single_apply, Finset.sum_ite_eq'] at this
    split_ifs at this <;> simp_all
  rw [detpoly_eq_sum, MvPolynomial.coeff_sum, Finset.sum_eq_single S]
  · simp [hX, MvPolynomial.coeff_C_mul, MvPolynomial.coeff_monomial]
  · intro T _ hT
    have : ∑ i ∈ Tᶜ, Finsupp.single i 1 ≠ ∑ i ∈ Sᶜ, Finsupp.single i 1 :=
      fun h ↦ hT (compl_injective (hinj h))
    simp [hX, MvPolynomial.coeff_C_mul, MvPolynomial.coeff_monomial, this]
  · simp

/-- Principal minor equivalence is equality of determinantal polynomials: the coefficient of
`∏_{i ∉ S} xᵢ` in `f_A = det(diag(x) + A)` is `det A[S]`. -/
theorem principalMinorEquivalent_iff_detpoly_eq :
    A.PrincipalMinorEquivalent B ↔ A.detpoly = B.detpoly := by
  refine ⟨fun h ↦ ?_, fun h S ↦ ?_⟩
  · rw [detpoly_eq_sum, detpoly_eq_sum]
    exact Finset.sum_congr rfl fun S _ ↦ by rw [h S]
  · rw [← coeff_detpoly_compl, ← coeff_detpoly_compl, h]

/-- Diagonally similar matrices have the same principal minors. -/
theorem DiagSimilar.principalMinorEquivalent (h : DiagSimilar A B) :
    A.PrincipalMinorEquivalent B := by
  obtain ⟨d, hd⟩ := diagSimilar_iff_forall_apply.1 h
  intro S
  have hS : A.principalSubmatrix S = diagonal (fun i : S ↦ (d i : R)) * B.principalSubmatrix S *
      diagonal (fun i : S ↦ ((d i)⁻¹ : Rˣ).val) := by
    ext i j
    simp [diagonal_mul, mul_diagonal, hd]
  rw [hS, det_mul, det_mul, det_diagonal, det_diagonal, mul_right_comm,
    ← Finset.prod_mul_distrib]
  simp

/-- Diagonally equivalent matrices have the same principal minors. -/
theorem DiagEquivalent.principalMinorEquivalent (h : DiagEquivalent A B) :
    A.PrincipalMinorEquivalent B := by
  rcases h with h | h
  · exact h.principalMinorEquivalent
  · exact h.principalMinorEquivalent.trans fun S ↦ det_transpose (B.principalSubmatrix S)

section CutTranspose

variable {X : Finset n} {p q u v : n → R}

omit [Fintype n] in
/-- Cut-transposing commutes with ring homomorphisms. -/
theorem cutTranspose_map {S : Type*} [CommRing S] (f : R →+* S) (A : Matrix n n R)
    (X : Finset n) (p q u v : n → R) :
    (A.cutTranspose X p q u v).map f =
      (A.map f).cutTranspose X (f ∘ p) (f ∘ q) (f ∘ u) (f ∘ v) := by
  ext i j
  by_cases hi : i ∈ X <;> by_cases hj : j ∈ X <;> simp [cutTranspose, hi, hj]

omit [Fintype n] [DecidableEq n] in
/-- A factorization of the cross blocks is preserved by ring homomorphisms. -/
theorem IsCutFactorization.map {S : Type*} [CommRing S] (f : R →+* S)
    (h : A.IsCutFactorization X p q u v) :
    (A.map f).IsCutFactorization X (f ∘ p) (f ∘ q) (f ∘ u) (f ∘ v) :=
  ⟨fun i hi j hj ↦ by simp [h.1 i hi j hj], fun i hi j hj ↦ by simp [h.2 i hi j hj]⟩

omit [Fintype n] in
/-- **CGGR Observation 3.7**: cut-transposing commutes with taking principal submatrices, with
the restricted cut and factors. -/
theorem principalSubmatrix_cutTranspose (A : Matrix n n R) (X S : Finset n) (p q u v : n → R) :
    (A.cutTranspose X p q u v).principalSubmatrix S =
      (A.principalSubmatrix S).cutTranspose (X.subtype (· ∈ S)) (p ∘ (↑)) (q ∘ (↑)) (u ∘ (↑))
        (v ∘ (↑)) := by
  ext i j
  simp [cutTranspose, Finset.mem_subtype]

omit [Fintype n] in
/-- A factorization of the cross blocks restricts to principal submatrices. -/
theorem IsCutFactorization.principalSubmatrix (h : A.IsCutFactorization X p q u v)
    (S : Finset n) :
    (A.principalSubmatrix S).IsCutFactorization (X.subtype (· ∈ S)) (p ∘ (↑)) (q ∘ (↑))
      (u ∘ (↑)) (v ∘ (↑)) :=
  ⟨fun i hi j hj ↦ h.1 i (Finset.mem_subtype.1 hi) j (by simpa using hj),
    fun i hi j hj ↦ h.2 i (Finset.mem_subtype.1 hi) j (by simpa using hj)⟩

omit [Fintype n] [DecidableEq n] in
private theorem vecMulVec_mul_mul_vecMulVec {l m k o : Type*} [Fintype m] [Fintype k]
    (a : l → R) (b : m → R) (K : Matrix m k R) (c : k → R) (d : o → R) :
    vecMulVec a b * K * vecMulVec c d = (b ⬝ᵥ (K *ᵥ c)) • vecMulVec a d := by
  ext i j
  simp only [mul_apply, vecMulVec_apply, smul_apply, smul_eq_mul, dotProduct, mulVec,
    Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ by ring

/-- `det ct_X(A) = det A` when the block `A[X]` is invertible. The Schur complements of `A[X]` in
`A` and in `ct_X(A)` are `N - s • u qᵀ` and its transpose, where `N = A[Xᶜ]` and
`s = vᵀ A[X]⁻¹ p`. -/
private theorem det_cutTranspose_of_isUnit (h : A.IsCutFactorization X p q u v)
    (hX : IsUnit (A.principalSubmatrix X).det) :
    (A.cutTranspose X p q u v).det = A.det := by
  let e := Equiv.sumCompl (· ∈ X)
  let M := A.principalSubmatrix X
  let N : Matrix {i // i ∉ X} {i // i ∉ X} R := A.submatrix (↑) (↑)
  have := invertibleOfIsUnitDet M hX
  have hA : A.submatrix e e = fromBlocks M (vecMulVec (fun i : X ↦ p i) fun j : {j // j ∉ X} ↦ q j)
      (vecMulVec (fun j : {j // j ∉ X} ↦ u j) fun i : X ↦ v i) N := by
    ext (i | i) (j | j)
    · rfl
    · simp [e, vecMulVec_apply, h.1 _ i.2 _ j.2]
    · simp [e, vecMulVec_apply, h.2 _ j.2 _ i.2]
    · rfl
  have hct : (A.cutTranspose X p q u v).submatrix e e =
      fromBlocks M (vecMulVec (fun i : X ↦ p i) fun j : {j // j ∉ X} ↦ u j)
        (vecMulVec (fun j : {j // j ∉ X} ↦ q j) fun i : X ↦ v i) Nᵀ := by
    ext (i | i) (j | j) <;> simp [e, M, N, cutTranspose, vecMulVec_apply, i.2, j.2]
  rw [← det_submatrix_equiv_self e, hct, ← det_submatrix_equiv_self e A, hA, det_fromBlocks₁₁,
    det_fromBlocks₁₁, vecMulVec_mul_mul_vecMulVec, vecMulVec_mul_mul_vecMulVec,
    ← det_transpose (N - _)]
  congr 2
  ext i j
  simp [vecMulVec_apply, mul_comm]

/-- **CGGR Lemma 2.12**, determinant case: `det ct_X(A) = det A`, for every factorization.

Perturb `A[X]` to `A[X] + t • 1` over `R[t]`. Its determinant `f` is monic, so `R[t]` embeds in
`R[t][f⁻¹]`, where `det_cutTranspose_of_isUnit` applies; then set `t = 0`. -/
theorem det_cutTranspose (h : A.IsCutFactorization X p q u v) :
    (A.cutTranspose X p q u v).det = A.det := by
  let At : Matrix n n (Polynomial R) :=
    A.map Polynomial.C + diagonal fun i ↦ if i ∈ X then Polynomial.X else 0
  have hAt : At.IsCutFactorization X (Polynomial.C ∘ p) (Polynomial.C ∘ q) (Polynomial.C ∘ u)
      (Polynomial.C ∘ v) := by
    refine ⟨fun i hi j hj ↦ ?_, fun i hi j hj ↦ ?_⟩
    · have hij : i ≠ j := by rintro rfl; exact hj hi
      simp [At, h.1 i hi j hj, diagonal_apply_ne _ hij]
    · have hij : j ≠ i := by rintro rfl; exact hj hi
      simp [At, h.2 i hi j hj, diagonal_apply_ne _ hij]
  -- the perturbed block is `charmatrix (-A[X])`, so its determinant is monic
  have hmonic : (At.principalSubmatrix X).det.Monic := by
    have : At.principalSubmatrix X = charmatrix (-A.principalSubmatrix X) := by
      ext i j
      rcases eq_or_ne i j with rfl | hij
      · simp [At, add_comm]
      · simp [At, hij, Subtype.val_injective.ne hij]
    rw [this]
    exact charpoly_monic _
  let f := (At.principalSubmatrix X).det
  let φ := algebraMap (Polynomial R) (Localization.Away f)
  have hφ : Function.Injective φ :=
    IsLocalization.injective _ (Submonoid.powers_le.2 hmonic.mem_nonZeroDivisors)
  have hunit : IsUnit ((At.map φ).principalSubmatrix X).det := by
    have : ((At.map φ).principalSubmatrix X).det = φ f := (RingHom.map_det φ _).symm
    rw [this]
    exact IsLocalization.Away.algebraMap_isUnit f
  have key : φ (At.cutTranspose X (Polynomial.C ∘ p) (Polynomial.C ∘ q) (Polynomial.C ∘ u)
      (Polynomial.C ∘ v)).det = φ At.det := by
    rw [RingHom.map_det, RingHom.map_det, RingHom.mapMatrix_apply, RingHom.mapMatrix_apply,
      cutTranspose_map]
    exact det_cutTranspose_of_isUnit (hAt.map φ) hunit
  -- set `t = 0`
  have h0 := congrArg (Polynomial.evalRingHom (0 : R)) (hφ key)
  rw [RingHom.map_det, RingHom.map_det, RingHom.mapMatrix_apply, RingHom.mapMatrix_apply,
    cutTranspose_map] at h0
  have hA0 : At.map (Polynomial.evalRingHom 0) = A := by
    ext i j
    rcases eq_or_ne i j with rfl | hij
    · by_cases hi : i ∈ X <;> simp [At, hi]
    · simp [At, hij]
  have hc (w : n → R) : ⇑(Polynomial.evalRingHom (0 : R)) ∘ (⇑Polynomial.C ∘ w) = w :=
    funext fun i ↦ by simp
  simpa only [hA0, hc] using h0

omit [Fintype n] in
/-- **CGGR Lemma 2.12** (Al Ahmadieh, Lemma 4.5): a cut-transpose has the same principal minors,
for every factorization of the cross blocks and without irreducibility.

Cut-transposing commutes with taking principal submatrices (`principalSubmatrix_cutTranspose`),
so this reduces to the determinant case `det_cutTranspose`. -/
theorem principalMinorEquivalent_cutTranspose {X : Finset n} {p q u v : n → R}
    (h : A.IsCutFactorization X p q u v) :
    A.PrincipalMinorEquivalent (A.cutTranspose X p q u v) := fun S ↦ by
  rw [principalSubmatrix_cutTranspose, det_cutTranspose (h.principalSubmatrix S)]

end CutTranspose

end CommRing

section Field

variable [Field 𝔽] {A B C : Matrix n n 𝔽}

theorem IsCutTransposeAt.principalMinorEquivalent {X : Finset n} (h : A.IsCutTransposeAt X B) :
    A.PrincipalMinorEquivalent B := by
  obtain ⟨-, p, q, u, v, hf, rfl⟩ := h
  exact principalMinorEquivalent_cutTranspose hf

theorem CutSeq.principalMinorEquivalent {Xs : List (Finset n)} (h : CutSeq A Xs C) :
    A.PrincipalMinorEquivalent C := by
  induction h with
  | nil A => exact .refl A
  | cons hstep _ ih => exact hstep.principalMinorEquivalent.trans ih

/-- The easy direction of CGGR Theorem 1.1. -/
theorem CutTransposeEquivalentVia.principalMinorEquivalent {Xs : List (Finset n)}
    (h : A.CutTransposeEquivalentVia Xs B) : A.PrincipalMinorEquivalent B := by
  obtain ⟨C, hC, hCB⟩ := h
  exact hC.principalMinorEquivalent.trans hCB.principalMinorEquivalent

end Field

end Matrix
