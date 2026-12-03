/-
Copyright (c) 2026 University of Washington Math AI Lab. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import DetPoly.CGGR.AdjugateCut
public import DetPoly.CGGR.HartfielLoewy
public import DetPoly.CGGR.Invariance
public import DetPoly.CGGR.Jacobi
public import DetPoly.CGGR.PrincipalMinors

/-!
# Reduction to nonzero off-diagonal entries (CGGR, step 4)

CGGR reduce Theorem 1.1 to matrices with nonzero off-diagonal entries by replacing `A` with
`(A + D)^adj` for a well-chosen diagonal `D` (Claim 4.1). That needs `|𝔽| > 10 n⁵` and, for small
fields, a field extension. We instead take the generic diagonal `D = diag(x₁, …, xₙ)` over
`𝔽(x) = Frac 𝔽[x]` (`genericCharmatrix`), as the Al Ahmadieh part of this repository does:
`A.genericCharmatrix.adjugate` is the matrix of `Matrix.hasCut_adjPoly_of_hasCut`
(`adjugate_genericCharmatrix`).

* `offDiagNeZero_adjugate_genericCharmatrix`: Hartfiel–Loewy, Theorem 1 (Al Ahmadieh, Lemma 4.2),
  from `CGGR.HartfielLoewy`.
* `rank_finsetSubmatrix_inv`: the nullity theorem for complementary blocks, and from it
  `hasCut_adjugate_add_diagonal_iff` (CGGR Lemma 2.6) and `IsIrred.adjugate`.
* `PrincipalMinorEquivalent.adjugate_add_diagonal`: CGGR Lemma 2.1 (`⇒`), from Jacobi's
  complementary minor identity `det_adjugate_principalSubmatrix` (`CGGR.Jacobi`).
* `CutTransposeEquivalentVia.of_adjugate_add_diagonal`: CGGR Lemma 2.15 (`⇐`), via Lemma 2.13
  `adjugate_cutTranspose_diagSimilar` and the chain lemma `CutSeq.of_adjugate_add_diagonal`.
* `CutTransposeEquivalentVia.of_map`: descent from a field extension back to `𝔽`, via
  `CutSeq.of_map` and `DiagEquivalent.of_map`.

Both chain lemmas re-choose a factorization at every step over the new matrix and compare with
the given chain by `DiagSimilar.cutTranspose`; the matrices along the chain stay irreducible by
`IsIrred.cutTranspose`.

## The `⇐` directions of CGGR Lemmas 2.1, 2.9 and 2.15

As stated in the conference version, these need `det (A + D) = det (B + D)`. That holds when `A`
and `B` are principal minor equivalent, the only case CGGR use. Without it they fail: for
`3 × 3` matrices `adj(-M) = adj(M)`, so `A = J - I`, `D = 2I` and `B = -A - 2D` give
`(A + D)^adj = (B + D)^adj`, while `A` and `B` have different diagonals.
-/

@[expose] public noncomputable section

namespace Matrix

section Generic

variable (𝔽 n : Type*) [Field 𝔽]

/-- The generic field `𝔽(xᵢ : i ∈ n)`. -/
abbrev genericField : Type _ := FractionRing (MvPolynomial n 𝔽)

/-- The inclusion `𝔽 → 𝔽(x)`. -/
def genericMap : 𝔽 →+* genericField 𝔽 n :=
  (algebraMap (MvPolynomial n 𝔽) (genericField 𝔽 n)).comp MvPolynomial.C

/-- The generic diagonal `(x₁, …, xₙ)`. -/
def genericDiag : n → genericField 𝔽 n :=
  fun i ↦ algebraMap (MvPolynomial n 𝔽) (genericField 𝔽 n) (MvPolynomial.X i)

end Generic

variable {𝔽 𝕂 n : Type*} [Fintype n] [DecidableEq n] [Field 𝔽] [Field 𝕂]

section GenericCharmatrix

/-- `A + diag(x)` over the generic field. -/
def genericCharmatrix (A : Matrix n n 𝔽) : Matrix n n (genericField 𝔽 n) :=
  A.map (genericMap 𝔽 n) + diagonal (genericDiag 𝔽 n)

omit [Fintype n] in
/-- `genericCharmatrix` is the repository's `mvCharmatrix`, viewed over the fraction field. -/
theorem genericCharmatrix_eq (A : Matrix n n 𝔽) :
    A.genericCharmatrix =
      A.mvCharmatrix.map (algebraMap (MvPolynomial n 𝔽) (genericField 𝔽 n)) := by
  ext i j
  by_cases h : i = j <;>
    simp [genericCharmatrix, mvCharmatrix, genericMap, genericDiag, h, add_comm]

/-- The adjugate of `genericCharmatrix` is the matrix of `Matrix.hasCut_adjPoly_of_hasCut`. -/
theorem adjugate_genericCharmatrix (A : Matrix n n 𝔽) :
    A.genericCharmatrix.adjugate =
      A.mvCharmatrix.adjugate.map (algebraMap (MvPolynomial n 𝔽) (genericField 𝔽 n)) := by
  rw [genericCharmatrix_eq]
  exact (RingHom.map_adjugate _ _).symm

/-- `f_A ≠ 0`: its coefficient of `x₁ ⋯ xₙ` is `1`. -/
theorem detpoly_ne_zero (A : Matrix n n 𝔽) : A.detpoly ≠ 0 := by
  intro h
  have hc := coeff_detpoly_compl A ∅
  have : IsEmpty (∅ : Finset n) := Finset.isEmpty_coe_sort.2 rfl
  rw [h, det_isEmpty] at hc
  simp at hc

theorem isUnit_det_genericCharmatrix (A : Matrix n n 𝔽) : IsUnit A.genericCharmatrix.det := by
  rw [genericCharmatrix_eq, ← RingHom.mapMatrix_apply, ← RingHom.map_det, isUnit_iff_ne_zero,
    map_ne_zero_iff _ (IsFractionRing.injective _ _)]
  exact A.detpoly_ne_zero

/-- **Hartfiel–Loewy (1984), Theorem 1** (Al Ahmadieh, Lemma 4.2): for irreducible `A`, the
entries of `(diag(x) + A)^adj` are nonzero. Let `V` be the vertex set of a shortest path from `i`
to `j` in the digraph of `A`; the coefficient of `∏_{k ∉ V} x_k` in the `(i, j)` entry is
`adj(A[V])ᵢⱼ`, which is `±` the product of the entries along that path (`CGGR.HartfielLoewy`). -/
theorem offDiagNeZero_adjugate_genericCharmatrix {A : Matrix n n 𝔽} (hA : A.IsIrred) :
    A.genericCharmatrix.adjugate.OffDiagNeZero := by
  intro i j _
  obtain ⟨S, hi, hj, hne⟩ := hA.exists_adjugate_principalSubmatrix_ne_zero i j
  rw [adjugate_genericCharmatrix, map_apply, ne_eq,
    map_eq_zero_iff _ (IsFractionRing.injective _ _)]
  intro h0
  apply hne
  rw [← coeff_adjugate_mvCharmatrix A hi hj, h0]
  simp

end GenericCharmatrix

section Adjugate

/-- A product of square matrices, restricted to rows `S` and columns `T`, splits along
`X ⊔ Xᶜ`. -/
theorem finsetSubmatrix_mul {R : Type*} [CommRing R] (P Q : Matrix n n R) (S T X : Finset n) :
    (P * Q).finsetSubmatrix S T = P.finsetSubmatrix S X * Q.finsetSubmatrix X T +
      P.finsetSubmatrix S Xᶜ * Q.finsetSubmatrix Xᶜ T := by
  ext i j
  change (P * Q) i j = ∑ k : X, P i k * Q k j + ∑ k : ↥Xᶜ, P i k * Q k j
  rw [Finset.sum_coe_sort X (fun k ↦ P i k * Q k j), Finset.sum_coe_sort Xᶜ (fun k ↦ P i k * Q k j),
    Finset.sum_add_sum_compl, mul_apply]

theorem finsetSubmatrix_one_compl {R : Type*} [CommRing R] (X : Finset n) :
    (1 : Matrix n n R).finsetSubmatrix X Xᶜ = 0 := by
  ext ⟨i, hi⟩ ⟨j, hj⟩
  have : i ≠ j := by rintro rfl; exact Finset.mem_compl.1 hj hi
  simp [this]

omit [Fintype n] in
theorem finsetSubmatrix_one_self {R : Type*} [CommRing R] (X : Finset n) :
    (1 : Matrix n n R).finsetSubmatrix X X = 1 :=
  submatrix_one_embedding (Function.Embedding.subtype _)

omit [Fintype n] [DecidableEq n] in
/-- If `D` maps `ker B` into `ker F`, with left inverse `H` there, then `rank F ≤ rank B`. -/
theorem rank_le_rank_of_mulVec {m m' p : Type*} [Fintype p] (B : Matrix m p 𝕂)
    (F : Matrix m' p 𝕂) (D H : Matrix p p 𝕂)
    (h : ∀ v, B *ᵥ v = 0 → F *ᵥ (D *ᵥ v) = 0 ∧ H *ᵥ (D *ᵥ v) = v) : F.rank ≤ B.rank := by
  have hB := LinearMap.finrank_range_add_finrank_ker B.mulVecLin
  have hF := LinearMap.finrank_range_add_finrank_ker F.mulVecLin
  have hker : Module.finrank 𝕂 (LinearMap.ker B.mulVecLin) ≤
      Module.finrank 𝕂 (LinearMap.ker F.mulVecLin) := by
    calc Module.finrank 𝕂 (LinearMap.ker B.mulVecLin)
        ≤ Module.finrank 𝕂 ((LinearMap.ker B.mulVecLin).map (H.mulVecLin ∘ₗ D.mulVecLin)) := by
          refine Submodule.finrank_mono fun v hv ↦ ⟨v, hv, ?_⟩
          rw [LinearMap.mem_ker, mulVecLin_apply] at hv
          simp [(h v hv).2]
      _ = Module.finrank 𝕂 (((LinearMap.ker B.mulVecLin).map D.mulVecLin).map H.mulVecLin) := by
          rw [Submodule.map_comp]
      _ ≤ Module.finrank 𝕂 ((LinearMap.ker B.mulVecLin).map D.mulVecLin) :=
          Submodule.finrank_map_le _ _
      _ ≤ Module.finrank 𝕂 (LinearMap.ker F.mulVecLin) := by
          refine Submodule.finrank_mono ?_
          rintro _ ⟨v, hv, rfl⟩
          simp only [SetLike.mem_coe, LinearMap.mem_ker, mulVecLin_apply] at hv ⊢
          exact (h v hv).1
  rw [rank, rank]
  omega

/-- **Nullity theorem** (Gustafson; Fiedler–Markham), complementary blocks: an off-diagonal block
of `M⁻¹` has the same rank as the corresponding block of `M`.

Write `M = [[A, B], [C, D]]` and `M⁻¹ = [[E, F], [G, H]]` along `X ⊔ Xᶜ`. From `M⁻¹ M = 1`,
`F D = -E B` and `H D = 1 - G B`, so `D` maps `ker B` into `ker F` with left inverse `H`;
symmetrically, from `M M⁻¹ = 1`, `H` maps `ker F` into `ker B` with left inverse `D`. -/
theorem rank_finsetSubmatrix_inv {M : Matrix n n 𝕂} (hM : IsUnit M.det) (X : Finset n) :
    (M⁻¹.finsetSubmatrix X Xᶜ).rank = (M.finsetSubmatrix X Xᶜ).rank := by
  have hNM := finsetSubmatrix_mul M⁻¹ M X Xᶜ X
  have hNM' := finsetSubmatrix_mul M⁻¹ M Xᶜ Xᶜ X
  have hMN := finsetSubmatrix_mul M M⁻¹ X Xᶜ X
  have hMN' := finsetSubmatrix_mul M M⁻¹ Xᶜ Xᶜ X
  rw [nonsing_inv_mul M hM, finsetSubmatrix_one_compl] at hNM
  rw [nonsing_inv_mul M hM, finsetSubmatrix_one_self] at hNM'
  rw [mul_nonsing_inv M hM, finsetSubmatrix_one_compl] at hMN
  rw [mul_nonsing_inv M hM, finsetSubmatrix_one_self] at hMN'
  apply le_antisymm
  · refine rank_le_rank_of_mulVec _ _ (M.finsetSubmatrix Xᶜ Xᶜ) (M⁻¹.finsetSubmatrix Xᶜ Xᶜ)
      fun v hv ↦ ⟨?_, ?_⟩
    · rw [mulVec_mulVec, eq_neg_of_add_eq_zero_right hNM.symm, neg_mulVec, ← mulVec_mulVec, hv,
        mulVec_zero, neg_zero]
    · rw [mulVec_mulVec, eq_sub_of_add_eq' hNM'.symm, sub_mulVec, one_mulVec, ← mulVec_mulVec,
        hv, mulVec_zero, sub_zero]
  · refine rank_le_rank_of_mulVec _ _ (M⁻¹.finsetSubmatrix Xᶜ Xᶜ) (M.finsetSubmatrix Xᶜ Xᶜ)
      fun v hv ↦ ⟨?_, ?_⟩
    · rw [mulVec_mulVec, eq_neg_of_add_eq_zero_right hMN.symm, neg_mulVec, ← mulVec_mulVec, hv,
        mulVec_zero, neg_zero]
    · rw [mulVec_mulVec, eq_sub_of_add_eq' hMN'.symm, sub_mulVec, one_mulVec, ← mulVec_mulVec,
        hv, mulVec_zero, sub_zero]

/-- The adjugate of an invertible matrix over a field is `det • inv`. -/
theorem adjugate_eq_det_smul_inv {M : Matrix n n 𝕂} (hM : IsUnit M.det) :
    M.adjugate = M.det • M⁻¹ := by
  rw [inv_def, Ring.inverse_eq_inv', smul_smul, mul_inv_cancel₀ hM.ne_zero, one_smul]

/-- The cross blocks of the adjugate of an invertible matrix have the same rank as those of the
matrix. -/
theorem rank_finsetSubmatrix_adjugate {M : Matrix n n 𝕂} (hM : IsUnit M.det) (X : Finset n) :
    (M.adjugate.finsetSubmatrix X Xᶜ).rank = (M.finsetSubmatrix X Xᶜ).rank := by
  rw [adjugate_eq_det_smul_inv hM, ← rank_finsetSubmatrix_inv hM X]
  exact rank_smul_of_mem_nonZeroDivisors _ (mem_nonZeroDivisors_of_ne_zero hM.ne_zero)

/-- Adding a diagonal matrix does not change the cross blocks. -/
theorem finsetSubmatrix_add_diagonal_compl (A : Matrix n n 𝕂) (d : n → 𝕂) (X : Finset n) :
    (A + diagonal d).finsetSubmatrix X Xᶜ = A.finsetSubmatrix X Xᶜ := by
  ext ⟨i, hi⟩ ⟨j, hj⟩
  have : i ≠ j := by rintro rfl; exact Finset.mem_compl.1 hj hi
  simp [this]

/-- **CGGR Lemma 2.6**: `A` and `(A + D)^adj` have the same cuts. The cross blocks of `A + D` are
those of `A`, and `(A + D)^adj = det (A + D) • (A + D)⁻¹`; apply `rank_finsetSubmatrix_inv`. -/
theorem hasCut_adjugate_add_diagonal_iff {A : Matrix n n 𝕂} {d : n → 𝕂}
    (hd : IsUnit (A + diagonal d).det) {X : Finset n} :
    (A + diagonal d).adjugate.HasCut X ↔ A.HasCut X := by
  have h₁ := rank_finsetSubmatrix_adjugate hd X
  have h₂ := rank_finsetSubmatrix_adjugate hd Xᶜ
  rw [finsetSubmatrix_add_diagonal_compl] at h₁ h₂
  rw [compl_compl] at h₂
  rw [HasCut, HasCut, h₁, h₂]

/-- **CGGR Lemma 2.1** (`⇒`): adjugates after a common diagonal shift have the same principal
minors. No invertibility is needed. -/
theorem PrincipalMinorEquivalent.adjugate_add_diagonal {R : Type*} [CommRing R]
    {A B : Matrix n n R} (h : A.PrincipalMinorEquivalent B) (d : n → R) :
    (A + diagonal d).adjugate.PrincipalMinorEquivalent (B + diagonal d).adjugate := by
  have hD := h.add_diagonal d
  intro S
  rcases S.eq_empty_or_nonempty with rfl | hS
  · have : IsEmpty (∅ : Finset n) := Finset.isEmpty_coe_sort.2 rfl
    simp only [det_isEmpty]
  · rw [det_adjugate_principalSubmatrix _ hS, det_adjugate_principalSubmatrix _ hS, hD.det_eq,
      hD Sᶜ]

omit [DecidableEq n] in
/-- A matrix over a field has rank zero only if it is zero. -/
theorem rank_eq_zero_iff {m p : Type*} [Fintype p] (M : Matrix m p 𝕂) : M.rank = 0 ↔ M = 0 := by
  classical
  rw [rank, Submodule.finrank_eq_zero, LinearMap.range_eq_bot]
  constructor
  · intro h
    ext i j
    simpa [mulVecLin_apply, mulVec_single] using
      congrFun (LinearMap.congr_fun h (Pi.single j 1)) i
  · rintro rfl
    ext
    simp

omit [Fintype n] in
/-- Irreducibility ignores the diagonal. -/
theorem isIrred_add_diagonal_iff [Finite n] {A : Matrix n n 𝕂} (d : n → 𝕂) :
    (A + diagonal d).IsIrred ↔ A.IsIrred := by
  have h₁ := isReducible_iff_exists_set (A := A + diagonal d)
  have h₂ := isReducible_iff_exists_set (A := A)
  have key (S : Set n) : (∀ i ∉ S, ∀ j ∈ S, (A + diagonal d) i j = 0) ↔
      ∀ i ∉ S, ∀ j ∈ S, A i j = 0 := by
    refine forall₂_congr fun i hi ↦ forall₂_congr fun j hj ↦ ?_
    have hij : i ≠ j := by rintro rfl; exact hi hj
    simp [diagonal_apply_ne _ hij]
  simp only [key] at h₁
  unfold IsReducible at h₁ h₂
  rw [← not_iff_not, h₁, h₂]

/-- Cuts ignore the diagonal. -/
theorem hasCut_add_diagonal_iff {A : Matrix n n 𝕂} (d : n → 𝕂) {X : Finset n} :
    (A + diagonal d).HasCut X ↔ A.HasCut X := by
  have h := finsetSubmatrix_add_diagonal_compl A d Xᶜ
  rw [compl_compl] at h
  rw [HasCut, HasCut, finsetSubmatrix_add_diagonal_compl, h]

/-- The adjugate of an invertible irreducible matrix is irreducible: by the nullity theorem, a
zero block `M⁻¹[Sᶜ, S]` forces a zero block `M[Sᶜ, S]`. -/
theorem IsIrred.adjugate {M : Matrix n n 𝕂} (hM : M.IsIrred) (hdet : IsUnit M.det) :
    M.adjugate.IsIrred := by
  by_contra hred
  obtain ⟨S, hS, hSu, hz⟩ := isReducible_iff_exists_finset.1 hred
  refine isReducible_iff_exists_finset.2 ⟨S, hS, hSu, ?_⟩ hM
  have hr := rank_finsetSubmatrix_adjugate hdet Sᶜ
  rw [compl_compl] at hr
  have h0 : M.adjugate.finsetSubmatrix Sᶜ S = 0 := by
    ext ⟨i, hi⟩ ⟨j, hj⟩
    exact hz i (Finset.mem_compl.1 hi) j hj
  rw [h0, rank_zero, eq_comm, rank_eq_zero_iff] at hr
  intro i hi j hj
  simpa using congrFun₂ hr ⟨i, Finset.mem_compl.2 hi⟩ ⟨j, hj⟩

/-- Diagonal similarity passes to inverses of invertible matrices. -/
theorem DiagSimilar.inv {M N : Matrix n n 𝕂} (hN : IsUnit N.det) (h : DiagSimilar M N) :
    DiagSimilar M⁻¹ N⁻¹ := by
  obtain ⟨d, rfl⟩ := h
  refine ⟨d, inv_eq_left_inv ?_⟩
  have h1 : diagonal (fun i ↦ ((d i)⁻¹ : 𝕂ˣ).val) * diagonal (fun i ↦ (d i).val) = 1 := by
    simp [diagonal_mul_diagonal]
  have h2 : diagonal (fun i ↦ (d i).val) * diagonal (fun i ↦ ((d i)⁻¹ : 𝕂ˣ).val) = 1 := by
    simp [diagonal_mul_diagonal]
  calc diagonal (fun i ↦ (d i).val) * N⁻¹ * diagonal (fun i ↦ ((d i)⁻¹ : 𝕂ˣ).val) *
        (diagonal (fun i ↦ (d i).val) * N * diagonal (fun i ↦ ((d i)⁻¹ : 𝕂ˣ).val))
      = diagonal (fun i ↦ (d i).val) * N⁻¹ *
          (diagonal (fun i ↦ ((d i)⁻¹ : 𝕂ˣ).val) * diagonal (fun i ↦ (d i).val)) * N *
          diagonal (fun i ↦ ((d i)⁻¹ : 𝕂ˣ).val) := by simp only [Matrix.mul_assoc]
    _ = 1 := by rw [h1, Matrix.mul_one, Matrix.mul_assoc _ N⁻¹ N, nonsing_inv_mul N hN,
          Matrix.mul_one, h2]

/-- Diagonal similarity cancels a common nonzero scalar. -/
theorem DiagSimilar.of_smul {M N : Matrix n n 𝕂} {c : 𝕂} (hc : c ≠ 0)
    (h : DiagSimilar (c • M) (c • N)) : DiagSimilar M N := by
  obtain ⟨d, hd⟩ := diagSimilar_iff_forall_apply.1 h
  refine diagSimilar_iff_forall_apply.2 ⟨d, fun i j ↦ mul_left_cancel₀ hc ?_⟩
  have := hd i j
  simp only [smul_apply, smul_eq_mul] at this
  rw [this]
  ring

/-- Matrices with the same nonzero determinant are diagonally similar if their adjugates are. -/
theorem DiagSimilar.of_adjugate {M N : Matrix n n 𝕂} (hM : IsUnit M.det)
    (hdet : M.det = N.det) (h : DiagSimilar M.adjugate N.adjugate) : DiagSimilar M N := by
  have hN : IsUnit N.det := hdet ▸ hM
  rw [adjugate_eq_det_smul_inv hM, adjugate_eq_det_smul_inv hN, ← hdet] at h
  have h' := (h.of_smul hM.ne_zero).inv (isUnit_nonsing_inv_det N hN)
  rwa [nonsing_inv_nonsing_inv M hM, nonsing_inv_nonsing_inv N hN] at h'

/-- Matrices with the same nonzero determinant are diagonally equivalent if their adjugates
are. -/
theorem DiagEquivalent.of_adjugate {M N : Matrix n n 𝕂} (hM : IsUnit M.det)
    (hdet : M.det = N.det) (h : DiagEquivalent M.adjugate N.adjugate) : DiagEquivalent M N := by
  rcases h with h | h
  · exact .inl (h.of_adjugate hM hdet)
  · rw [adjugate_transpose] at h
    exact .inr (h.of_adjugate hM (hdet.trans (det_transpose N).symm))

/-- Diagonal equivalence cancels a common diagonal shift. -/
theorem DiagEquivalent.of_add_diagonal {M N : Matrix n n 𝕂} {d : n → 𝕂}
    (h : DiagEquivalent (M + diagonal d) (N + diagonal d)) : DiagEquivalent M N := by
  have key {P : Matrix n n 𝕂} (hP : DiagSimilar (M + diagonal d) (P + diagonal d)) :
      DiagSimilar M P := by
    obtain ⟨e, he⟩ := diagSimilar_iff_forall_apply.1 hP
    refine diagSimilar_iff_forall_apply.2 ⟨e, fun i j ↦ ?_⟩
    have := he i j
    rcases eq_or_ne i j with rfl | hij
    · simp only [add_apply, diagonal_apply_eq] at this
      have he0 : ((e i : 𝕂) * ↑(e i)⁻¹) = 1 := by simp
      linear_combination this + (P i i + d i) * he0 - P i i * he0
    · simpa [diagonal_apply_ne _ hij] using this
  rcases h with h | h
  · exact .inl (key h)
  · rw [transpose_add, diagonal_transpose] at h
    exact .inr (key h)

/-- **CGGR Lemma 2.13**: cut-transposing commutes with the adjugate, up to diagonal similarity.
Stated for invertible `A`, the only case used.

With `M = A[X]` and `N = A[Xᶜ]`, the factors `P = adj(M) p`, `Q = -adj(N)ᵀ q`, `U = -adj(N) u`,
`V = adj(M)ᵀ v` factor `adj A`, and `adj (ct_X(A)) = ct_X(adj A, P, Q, U, V)` exactly, over any
commutative ring (`exists_adjugate_cutTranspose`). Remark 2.11 for the irreducible `adj A`
(`IsIrred.adjugate`) then handles the other factorizations. -/
theorem adjugate_cutTranspose_diagSimilar {A : Matrix n n 𝕂} (hA : A.IsIrred)
    (hdet : IsUnit A.det) {X : Finset n} (hX : A.HasCut X) {p q u v p' q' u' v' : n → 𝕂}
    (hf : A.IsCutFactorization X p q u v) (hf' : A.adjugate.IsCutFactorization X p' q' u' v') :
    DiagSimilar (A.cutTranspose X p q u v).adjugate (A.adjugate.cutTranspose X p' q' u' v') := by
  obtain ⟨P, Q, U, V, hP, heq⟩ := exists_adjugate_cutTranspose hf
  rw [heq]
  exact cutTranspose_diagSimilar_cutTranspose (hA.adjugate hdet) hX.nonempty hX.compl_nonempty
    hP hf'

/-- The chain behind CGGR Lemma 2.15: a cut sequence from a matrix diagonally similar to
`(A + D)^adj` comes from a cut sequence from `A` with the same sets, along which `det (· + D)`
is constant and the adjugates stay diagonally similar. Each step uses Lemma 2.6 (the cut is a
cut of `A`), `ct_X(A + D) = ct_X(A) + D`, Lemma 2.13, and Remark 2.11. -/
theorem CutSeq.of_adjugate_add_diagonal {d : n → 𝕂} {Xs : List (Finset n)} :
    ∀ {A G' C' : Matrix n n 𝕂}, A.IsIrred → IsUnit (A + diagonal d).det →
      DiagSimilar G' (A + diagonal d).adjugate → CutSeq G' Xs C' →
      ∃ C, CutSeq A Xs C ∧ (C + diagonal d).det = (A + diagonal d).det ∧
        DiagSimilar C' (C + diagonal d).adjugate := by
  induction Xs with
  | nil =>
    rintro A G' C' - - hd ⟨⟩
    exact ⟨A, .nil A, rfl, hd⟩
  | cons X Xs ih =>
    rintro A G' C' hA hu hd (_ | ⟨⟨hX', p', q', u', v', hf', rfl⟩, hrest⟩)
    have hadjX : (A + diagonal d).adjugate.HasCut X := hd.hasCut_iff.1 hX'
    have hX : A.HasCut X := (hasCut_adjugate_add_diagonal_iff hu).1 hadjX
    obtain ⟨p, q, u, v, hf⟩ := hX.exists_isCutFactorization
    have hfD := (isCutFactorization_add_diagonal_iff d).2 hf
    have hirrD := (isIrred_add_diagonal_iff d).2 hA
    have hA₁ : A.cutTranspose X p q u v + diagonal d =
        (A + diagonal d).cutTranspose X p q u v := (cutTranspose_add_diagonal _ _ _ _ _ _ _).symm
    have hdet₁ : (A.cutTranspose X p q u v + diagonal d).det = (A + diagonal d).det := by
      rw [hA₁]
      exact det_cutTranspose hfD
    obtain ⟨p'', q'', u'', v'', hf''⟩ := hadjX.exists_isCutFactorization
    have h213 := adjugate_cutTranspose_diagSimilar hirrD hu ((hasCut_add_diagonal_iff d).2 hX)
      hfD hf''
    have hct := hd.cutTranspose (hirrD.adjugate hu) hX.nonempty hX.compl_nonempty hf' hf''
    rw [← hA₁] at h213
    obtain ⟨C, hC, hCdet, hCd⟩ := ih (hA.cutTranspose hX.nonempty hX.compl_nonempty hf)
      (hdet₁ ▸ hu) (hct.trans h213.symm) hrest
    exact ⟨C, .cons ⟨hX, p, q, u, v, hf, rfl⟩ hC, hCdet.trans hdet₁, hCd⟩

/-- **CGGR Lemma 2.15** (`⇐`), with the determinant hypothesis that the conference version
omits (see the module docstring). Irreducibility of `B` is not needed. -/
theorem CutTransposeEquivalentVia.of_adjugate_add_diagonal {A B : Matrix n n 𝕂} (hA : A.IsIrred)
    (_hB : B.IsIrred) {d : n → 𝕂} (hAd : IsUnit (A + diagonal d).det)
    (hdet : (A + diagonal d).det = (B + diagonal d).det) {Xs : List (Finset n)}
    (h : (A + diagonal d).adjugate.CutTransposeEquivalentVia Xs (B + diagonal d).adjugate) :
    A.CutTransposeEquivalentVia Xs B := by
  obtain ⟨C', hC', hC'B⟩ := h
  obtain ⟨C, hC, hCdet, hCd⟩ := CutSeq.of_adjugate_add_diagonal hA hAd (DiagSimilar.refl _) hC'
  refine ⟨C, hC, DiagEquivalent.of_add_diagonal (d := d) ?_⟩
  exact DiagEquivalent.of_adjugate (hCdet ▸ hAd) (hCdet.trans hdet)
    (hCd.symm.diagEquivalent.trans hC'B)

end Adjugate

section Descent

omit [Fintype n] [DecidableEq n] in
/-- Irreducibility does not depend on the field. -/
theorem isIrred_map_iff [Finite n] (f : 𝔽 →+* 𝕂) {A : Matrix n n 𝔽} :
    (A.map f).IsIrred ↔ A.IsIrred := by
  have h₁ := isReducible_iff_exists_set (A := A.map f)
  have h₂ := isReducible_iff_exists_set (A := A)
  simp only [map_apply, map_eq_zero_iff f f.injective] at h₁
  unfold IsReducible at h₁ h₂
  rw [← not_iff_not, h₁, h₂]

/-- Cuts do not depend on the field: rank is invariant under field extension. -/
theorem hasCut_map_iff (f : 𝔽 →+* 𝕂) {A : Matrix n n 𝔽} {X : Finset n} :
    (A.map f).HasCut X ↔ A.HasCut X := by
  simp only [hasCut_iff_cross, map_apply, ← map_mul, f.injective.eq_iff]

/-- Diagonal similarity descends from a field extension when the target is irreducible: along
each edge of `B`, `dⱼ / dᵢ = f (Bᵢⱼ / Cᵢⱼ)`, so the ratios `dᵢ / dᵣ` lie in `𝔽` on a set that
nothing leaves, which is everything. -/
theorem DiagSimilar.of_map (f : 𝔽 →+* 𝕂) {B C : Matrix n n 𝔽} (hB : B.IsIrred)
    (h : DiagSimilar (C.map f) (B.map f)) : DiagSimilar C B := by
  rcases isEmpty_or_nonempty n with hn | ⟨⟨r⟩⟩
  · exact ⟨1, Subsingleton.elim _ _⟩
  obtain ⟨d, hd⟩ := diagSimilar_iff_forall_apply.1 h
  simp only [map_apply, Units.val_inv_eq_inv_val] at hd
  have hd0 (i : n) : (d i : 𝕂) ≠ 0 := (d i).ne_zero
  have hS : ∀ i, ∃ a : 𝔽, f a = d i * (d r : 𝕂)⁻¹ := by
    by_contra! hS
    obtain ⟨i₀, hi₀⟩ := hS
    refine isReducible_iff_exists_set.2
      ⟨{i | ∀ a, f a ≠ d i * (d r : 𝕂)⁻¹}, ⟨i₀, hi₀⟩, ⟨r, ?_⟩, fun i hi j hj ↦ ?_⟩ hB
    · simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_forall, not_not]
      exact ⟨1, by rw [map_one, mul_inv_cancel₀ (hd0 r)]⟩
    · simp only [Set.mem_ofPred_eq, not_forall, not_not] at hi hj
      obtain ⟨a, ha⟩ := hi
      by_contra hij
      have hC : C i j ≠ 0 := by
        intro h0
        have := hd i j
        rw [h0, map_zero] at this
        exact mul_ne_zero (mul_ne_zero (hd0 i) ((map_ne_zero f).2 hij)) (inv_ne_zero (hd0 j))
          this.symm
      apply hj (a * B i j / C i j)
      rw [map_div₀, map_mul, ha, hd i j]
      field_simp [(map_ne_zero f).2 hij]
  choose a ha using hS
  have ha0 (i : n) : a i ≠ 0 := by
    intro h0
    have := ha i
    rw [h0, map_zero] at this
    exact mul_ne_zero (hd0 i) (inv_ne_zero (hd0 r)) this.symm
  rw [diagSimilar_iff_forall_apply]
  refine ⟨fun i ↦ Units.mk0 (a i) (ha0 i), fun i j ↦ f.injective ?_⟩
  simp only [Units.val_inv_eq_inv_val, Units.val_mk0, map_mul, map_inv₀, ha, hd]
  field_simp

/-- Diagonal equivalence descends from a field extension when the target is irreducible. -/
theorem DiagEquivalent.of_map (f : 𝔽 →+* 𝕂) {B C : Matrix n n 𝔽} (hB : B.IsIrred)
    (h : DiagEquivalent (C.map f) (B.map f)) : DiagEquivalent C B := by
  rcases h with h | h
  · exact .inl (h.of_map f hB)
  · -- transpose both sides
    have h' : DiagSimilar (Cᵀ.map f) (B.map f) := by
      simpa [transpose_map] using h.transpose
    exact .inr (by simpa using (h'.of_map f hB).transpose)

/-- A cut sequence from a matrix diagonally similar to `A.map f` comes, up to diagonal
similarity at the end, from a cut sequence from `A` with the same sets. -/
theorem CutSeq.of_map (f : 𝔽 →+* 𝕂) {Xs : List (Finset n)} :
    ∀ {A : Matrix n n 𝔽} {A' C' : Matrix n n 𝕂}, A.IsIrred → DiagSimilar A' (A.map f) →
      CutSeq A' Xs C' → ∃ C, CutSeq A Xs C ∧ DiagSimilar C' (C.map f) := by
  induction Xs with
  | nil =>
    rintro A A' C' - hd ⟨⟩
    exact ⟨A, .nil A, hd⟩
  | cons X Xs ih =>
    rintro A A' C' hA hd (_ | ⟨⟨hX', p', q', u', v', hf', rfl⟩, hrest⟩)
    have hX : A.HasCut X := (hasCut_map_iff f).1 (hd.hasCut_iff.1 hX')
    obtain ⟨p, q, u, v, hf⟩ := hX.exists_isCutFactorization
    have hct : DiagSimilar (A'.cutTranspose X p' q' u' v')
        ((A.cutTranspose X p q u v).map f) := by
      rw [cutTranspose_map]
      exact hd.cutTranspose ((isIrred_map_iff f).2 hA) hX.nonempty hX.compl_nonempty hf'
        (hf.map f)
    obtain ⟨C, hC, hCd⟩ := ih (hA.cutTranspose hX.nonempty hX.compl_nonempty hf) hct hrest
    exact ⟨C, .cons ⟨hX, p, q, u, v, hf, rfl⟩ hC, hCd⟩

/-- Cut-transpose equivalence descends from a field extension. The cuts are the same sets
(`hasCut_map_iff`). Factors over `𝔽` give a chain over `𝔽` whose image is diagonally similar,
step by step, to the given chain, since factorizations of an irreducible matrix agree up to
scalars. The final diagonal equivalence descends by `DiagEquivalent.of_map`. -/
theorem CutTransposeEquivalentVia.of_map (f : 𝔽 →+* 𝕂) {A B : Matrix n n 𝔽} (hA : A.IsIrred)
    (hB : B.IsIrred) {Xs : List (Finset n)}
    (h : (A.map f).CutTransposeEquivalentVia Xs (B.map f)) :
    A.CutTransposeEquivalentVia Xs B := by
  obtain ⟨C', hC', hC'B⟩ := h
  obtain ⟨C, hC, hCd⟩ := CutSeq.of_map f hA (DiagSimilar.refl _) hC'
  exact ⟨C, hC, DiagEquivalent.of_map f hB (hCd.symm.diagEquivalent.trans hC'B)⟩

theorem CutTransposeEquivalentWithin.of_map (f : 𝔽 →+* 𝕂) {A B : Matrix n n 𝔽}
    (hA : A.IsIrred) (hB : B.IsIrred) {k : ℕ}
    (h : (A.map f).CutTransposeEquivalentWithin k (B.map f)) :
    A.CutTransposeEquivalentWithin k B := by
  obtain ⟨Xs, hlen, hXs⟩ := h
  exact ⟨Xs, hlen, hXs.of_map f hA hB⟩

end Descent

end Matrix
