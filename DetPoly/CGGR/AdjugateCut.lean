/-
Copyright (c) 2026 University of Washington Math AI Lab. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import DetPoly.CGGR.PrincipalMinors

/-!
# The adjugate of a cut-transpose

Over any commutative ring, the adjugate of a cut-transpose is a cut-transpose of the adjugate,
for one explicit factorization (the identity behind CGGR Lemma 2.13). Write `M = A[X]`,
`N = A[Xᶜ]`, `A[X, Xᶜ] = p qᵀ` and `A[Xᶜ, X] = u vᵀ`. Then
`adj(A)[X, Xᶜ] = P Qᵀ` and `adj(A)[Xᶜ, X] = U Vᵀ` with
`P = adj(M) p`, `Q = -adj(N)ᵀ q`, `U = -adj(N) u`, `V = adj(M)ᵀ v`, and
`adj(ct_X(A, p, q, u, v)) = ct_X(adj A, P, Q, U, V)`.

## Main results

* `det_fromBlocks_vecMulVec`: a block determinant formula when the top right block has rank one,
  `det [[M, p qᵀ], [C, N]] = det M det N - qᵀ adj(N) C adj(M) p`. No invertibility is needed.
* `adjugate_apply_of_cross_eq_mul`: if `A[X, Xᶜ] = p qᵀ`, then
  `adj(A)[X, Xᶜ] = -adj(M) p qᵀ adj(N)`.
* `adjugate_cutTranspose_apply_of_mem`, `adjugate_cutTranspose_apply_of_notMem`: the diagonal
  blocks of `adj(ct_X(A))` are `adj(A)[X]` and `adj(A)[Xᶜ]ᵀ`.
* `exists_adjugate_cutTranspose`: the identity above.

## Proof

The block formula holds for invertible `M` and `N` by the Schur complement and the matrix
determinant lemma; perturbing `M` and `N` to `M + t • 1` and `N + t • 1` over `R[t]` removes the
invertibility (as in `det_cutTranspose`). For `i ∈ X` and `j ∉ X`, the determinant is linear in
row `j`, so `det A' = det A + adj(A) i j` for `A' = A` with `eᵢ` added to row `j`; that only
changes `A[Xᶜ, X]`, and the block formula for `A` and `A'` gives the cross entry. For `i, j ∈ X`,
replacing row `j` of `ct_X(A)` by `eᵢ` gives a cut-transpose of `A` with row `j` replaced by `eᵢ`,
so `det_cutTranspose` gives the diagonal entry.
-/

@[expose] public section

namespace Matrix

variable {R : Type*} [CommRing R]

section BlockDet

variable {m o : Type*} [Fintype m] [DecidableEq m] [Fintype o] [DecidableEq o]

private theorem det_fromBlocks_vecMulVec_of_isUnit (M : Matrix m m R) (N : Matrix o o R)
    (C : Matrix o m R) (p : m → R) (q : o → R) (hM : IsUnit M.det) (hN : IsUnit N.det) :
    (fromBlocks M (vecMulVec p q) C N).det =
      M.det * N.det - (q ᵥ* N.adjugate) ⬝ᵥ (C *ᵥ (M.adjugate *ᵥ p)) := by
  have := invertibleOfIsUnitDet M hM
  have hw : C * ⅟M * vecMulVec p q =
      -(replicateCol Unit (-(C *ᵥ (⅟M *ᵥ p))) * replicateRow Unit q) := by
    rw [Matrix.mul_assoc, mul_vecMulVec, mul_vecMulVec, ← vecMulVec_eq]
    ext i j
    simp [vecMulVec_apply]
  rw [det_fromBlocks₁₁, hw, sub_neg_eq_add, det_add_replicateCol_mul_replicateRow hN,
    det_unique (1 + _), add_apply, one_apply_eq, ← replicateRow_vecMul,
    replicateRow_mul_replicateCol_apply, invOf_eq_nonsing_inv, inv_def, inv_def,
    ← dotProduct_mulVec q N.adjugate]
  simp only [smul_mulVec, mulVec_smul, vecMul_smul, dotProduct_smul, smul_dotProduct,
    dotProduct_neg, smul_eq_mul, ← dotProduct_mulVec]
  have hμ := Ring.mul_inverse_cancel _ hM
  have hν := Ring.mul_inverse_cancel _ hN
  set s := q ⬝ᵥ (N.adjugate *ᵥ (C *ᵥ (M.adjugate *ᵥ p)))
  linear_combination (-s * Ring.inverse N.det * N.det) * hμ - s * hν

/-- The two sides of `det_fromBlocks_vecMulVec` commute with ring homomorphisms. -/
private theorem map_det_fromBlocks_vecMulVec {S : Type*} [CommRing S] (g : R →+* S)
    (M : Matrix m m R) (N : Matrix o o R) (C : Matrix o m R) (p : m → R) (q : o → R) :
    g (fromBlocks M (vecMulVec p q) C N).det =
        (fromBlocks (M.map g) (vecMulVec (g ∘ p) (g ∘ q)) (C.map g) (N.map g)).det ∧
      g (M.det * N.det - (q ᵥ* N.adjugate) ⬝ᵥ (C *ᵥ (M.adjugate *ᵥ p))) =
        (M.map g).det * (N.map g).det -
          ((g ∘ q) ᵥ* (N.map g).adjugate) ⬝ᵥ (C.map g *ᵥ ((M.map g).adjugate *ᵥ (g ∘ p))) := by
  refine ⟨?_, ?_⟩
  · rw [RingHom.map_det, RingHom.mapMatrix_apply, fromBlocks_map]
    congr 2
    ext i j
    simp [vecMulVec_apply]
  · have h₁ : g ∘ (q ᵥ* N.adjugate) = (g ∘ q) ᵥ* (N.map g).adjugate := funext fun i ↦ by
      rw [Function.comp_apply, RingHom.map_vecMul, ← RingHom.mapMatrix_apply,
        RingHom.map_adjugate, RingHom.mapMatrix_apply]
    have h₂ : g ∘ (C *ᵥ (M.adjugate *ᵥ p)) = C.map g *ᵥ ((M.map g).adjugate *ᵥ (g ∘ p)) := by
      have h₃ : g ∘ (M.adjugate *ᵥ p) = (M.map g).adjugate *ᵥ (g ∘ p) := funext fun i ↦ by
        rw [Function.comp_apply, RingHom.map_mulVec, ← RingHom.mapMatrix_apply,
          RingHom.map_adjugate, RingHom.mapMatrix_apply]
      funext i
      rw [Function.comp_apply, RingHom.map_mulVec, h₃]
    rw [map_sub, map_mul, RingHom.map_det, RingHom.map_det, RingHom.map_dotProduct, h₁, h₂]
    rfl

/-- **Block determinant formula** for a rank-one top right block:
`det [[M, p qᵀ], [C, N]] = det M det N - qᵀ adj(N) C adj(M) p`, over any commutative ring.

For invertible `M` and `N` this is the Schur complement and the matrix determinant lemma. In
general, perturb `M` and `N` to `M + t • 1` and `N + t • 1` over `R[t]`, whose determinants are
monic, invert them in a localization, and set `t = 0`. -/
theorem det_fromBlocks_vecMulVec (M : Matrix m m R) (N : Matrix o o R) (C : Matrix o m R)
    (p : m → R) (q : o → R) :
    (fromBlocks M (vecMulVec p q) C N).det =
      M.det * N.det - (q ᵥ* N.adjugate) ⬝ᵥ (C *ᵥ (M.adjugate *ᵥ p)) := by
  let Mt := charmatrix (-M)
  let Nt := charmatrix (-N)
  let f := Mt.det * Nt.det
  have hf : f.Monic := (charpoly_monic _).mul (charpoly_monic _)
  let φ := algebraMap (Polynomial R) (Localization.Away f)
  have hφ : Function.Injective φ :=
    IsLocalization.injective _ (Submonoid.powers_le.2 hf.mem_nonZeroDivisors)
  have hu : IsUnit ((Mt.map φ).det * (Nt.map φ).det) := by
    rw [← RingHom.mapMatrix_apply, ← RingHom.mapMatrix_apply, ← RingHom.map_det,
      ← RingHom.map_det, ← map_mul]
    exact IsLocalization.Away.algebraMap_isUnit f
  have key := congrArg₂ (· = ·)
    (map_det_fromBlocks_vecMulVec φ Mt Nt (C.map Polynomial.C) (Polynomial.C ∘ p)
      (Polynomial.C ∘ q)).1
    (map_det_fromBlocks_vecMulVec φ Mt Nt (C.map Polynomial.C) (Polynomial.C ∘ p)
      (Polynomial.C ∘ q)).2
  rw [eq_iff_iff, hφ.eq_iff] at key
  have h0 := congrArg (Polynomial.evalRingHom (0 : R))
    (key.2 (det_fromBlocks_vecMulVec_of_isUnit _ _ _ _ _ (isUnit_of_mul_isUnit_left hu)
      (isUnit_of_mul_isUnit_right hu)))
  rw [(map_det_fromBlocks_vecMulVec _ _ _ _ _ _).1,
    (map_det_fromBlocks_vecMulVec _ _ _ _ _ _).2] at h0
  have hp : ⇑(Polynomial.evalRingHom (0 : R)) ∘ (⇑Polynomial.C ∘ p) = p := funext fun i ↦ by simp
  have hq : ⇑(Polynomial.evalRingHom (0 : R)) ∘ (⇑Polynomial.C ∘ q) = q := funext fun i ↦ by simp
  have hM0 : Mt.map (Polynomial.evalRingHom 0) = M := by
    ext i j
    rcases eq_or_ne i j with rfl | hij
    · simp [Mt]
    · simp [Mt, hij]
  have hN0 : Nt.map (Polynomial.evalRingHom 0) = N := by
    ext i j
    rcases eq_or_ne i j with rfl | hij
    · simp [Nt]
    · simp [Nt, hij]
  have hC0 : (C.map Polynomial.C).map (Polynomial.evalRingHom 0) = C := by
    ext i j
    simp
  rwa [hM0, hN0, hC0, hp, hq] at h0

end BlockDet

variable {n : Type*} [Fintype n] [DecidableEq n] {A : Matrix n n R} {X : Finset n}

/-- **Block determinant formula** on `n`, for a cut-like set `X` with `A[X, Xᶜ] = p qᵀ`:
`det A = det A[X] det A[Xᶜ] - qᵀ adj(A[Xᶜ]) A[Xᶜ, X] adj(A[X]) p`. -/
theorem det_eq_of_cross_eq_mul {p q : n → R} (h : ∀ i ∈ X, ∀ j ∉ X, A i j = p i * q j) :
    A.det = (A.submatrix ((↑) : X → n) (↑)).det *
        (A.submatrix ((↑) : {j // j ∉ X} → n) (↑)).det -
      ((fun j : {j // j ∉ X} ↦ q j) ᵥ* (A.submatrix ((↑) : {j // j ∉ X} → n) (↑)).adjugate) ⬝ᵥ
        (A.submatrix ((↑) : {j // j ∉ X} → n) ((↑) : X → n) *ᵥ
          ((A.submatrix ((↑) : X → n) (↑)).adjugate *ᵥ fun i : X ↦ p i)) := by
  let e := Equiv.sumCompl (· ∈ X)
  have hA : A.submatrix e e = fromBlocks (A.submatrix ((↑) : X → n) (↑))
      (vecMulVec (fun i : X ↦ p i) fun j : {j // j ∉ X} ↦ q j)
      (A.submatrix ((↑) : {j // j ∉ X} → n) ((↑) : X → n))
      (A.submatrix ((↑) : {j // j ∉ X} → n) (↑)) := by
    ext (i | i) (j | j)
    · rfl
    · simp [e, vecMulVec_apply, h _ i.2 _ j.2]
    · rfl
    · rfl
  rw [← det_submatrix_equiv_self e A, hA, det_fromBlocks_vecMulVec]

/-- **Cross block of the adjugate**: if `A[X, Xᶜ] = p qᵀ`, then
`adj(A)[X, Xᶜ] = -adj(A[X]) p qᵀ adj(A[Xᶜ])`.

The determinant is linear in row `j`, so adding `eᵢ` to row `j` adds `adj(A) i j` to it. That
changes only the block `A[Xᶜ, X]`, by `eⱼ eᵢᵀ`; compare `det_eq_of_cross_eq_mul` before and
after. -/
theorem adjugate_apply_of_cross_eq_mul {p q : n → R} (h : ∀ i ∈ X, ∀ j ∉ X, A i j = p i * q j)
    {i j : n} (hi : i ∈ X) (hj : j ∉ X) :
    A.adjugate i j = -(((A.submatrix ((↑) : X → n) (↑)).adjugate *ᵥ fun k : X ↦ p k) ⟨i, hi⟩ *
      ((fun k : {k // k ∉ X} ↦ q k) ᵥ*
        (A.submatrix ((↑) : {k // k ∉ X} → n) (↑)).adjugate) ⟨j, hj⟩) := by
  set A' := A.updateRow j (A j + Pi.single i 1) with hA'
  have hdet : A'.det = A.det + A.adjugate i j := by
    rw [hA', det_updateRow_add, updateRow_eq_self, adjugate_apply]
  have hne : ∀ k ∈ X, k ≠ j := fun k hk ↦ by rintro rfl; exact hj hk
  have h' : ∀ k ∈ X, ∀ l ∉ X, A' k l = p k * q l := fun k hk l hl ↦ by
    rw [hA', updateRow_ne (hne k hk)]
    exact h k hk l hl
  have hM : A'.submatrix ((↑) : X → n) ((↑) : X → n) =
      A.submatrix ((↑) : X → n) ((↑) : X → n) := by
    ext k l
    simp [hA', updateRow_ne (hne k k.2)]
  have hN : A'.submatrix ((↑) : {k // k ∉ X} → n) ((↑) : {k // k ∉ X} → n) =
      A.submatrix ((↑) : {k // k ∉ X} → n) ((↑) : {k // k ∉ X} → n) := by
    ext k l
    have hli : (l : n) ≠ i := by rintro h; exact l.2 (h ▸ hi)
    by_cases hk : (k : n) = j
    · simp [hA', hk, hli]
    · simp [hA', updateRow_ne hk]
  have hC : A'.submatrix ((↑) : {k // k ∉ X} → n) ((↑) : X → n) =
      A.submatrix ((↑) : {k // k ∉ X} → n) ((↑) : X → n) + single ⟨j, hj⟩ ⟨i, hi⟩ 1 := by
    ext k l
    by_cases hk : (k : n) = j <;> by_cases hl : (l : n) = i
    · simp [hA', hk, hl, single_apply, Subtype.ext_iff]
    · simp [hA', hk, hl, Ne.symm hl, Subtype.ext_iff]
    · simp [hA', hk, hl, Ne.symm hk, Subtype.ext_iff]
    · simp [hA', hk, Ne.symm hk, Subtype.ext_iff]
  have e₁ := det_eq_of_cross_eq_mul h
  have e₂ := det_eq_of_cross_eq_mul h'
  rw [hM, hN, hC, add_mulVec, dotProduct_add, single_mulVec, ← Pi.single, dotProduct_single,
    one_mul] at e₂
  linear_combination e₂ - e₁ - hdet

/-- The other cross block: if `A[Xᶜ, X] = u vᵀ`, then
`adj(A)[Xᶜ, X] = -adj(A[Xᶜ]) u vᵀ adj(A[X])`. This is `adjugate_apply_of_cross_eq_mul` for
`Aᵀ`. -/
theorem adjugate_apply_of_cross_eq_mul' {u v : n → R} (h : ∀ i ∈ X, ∀ j ∉ X, A j i = u j * v i)
    {i j : n} (hi : i ∈ X) (hj : j ∉ X) :
    A.adjugate j i = -(((A.submatrix ((↑) : {k // k ∉ X} → n) (↑)).adjugate *ᵥ
        fun k : {k // k ∉ X} ↦ u k) ⟨j, hj⟩ *
      ((fun k : X ↦ v k) ᵥ* (A.submatrix ((↑) : X → n) (↑)).adjugate) ⟨i, hi⟩) := by
  have hT : ∀ i ∈ X, ∀ j ∉ X, Aᵀ i j = v i * u j := fun i hi j hj ↦ by
    rw [transpose_apply, h i hi j hj, mul_comm]
  rw [← transpose_apply A.adjugate, adjugate_transpose, adjugate_apply_of_cross_eq_mul hT hi hj,
    ← transpose_submatrix, ← transpose_submatrix, ← adjugate_transpose, ← adjugate_transpose,
    mulVec_transpose, vecMul_transpose, mul_comm]

/-- Swapping the roles of `X` and `Xᶜ` in a factorization. -/
theorem IsCutFactorization.compl {p q u v : n → R} (h : A.IsCutFactorization X p q u v) :
    A.IsCutFactorization Xᶜ u v p q :=
  ⟨fun i hi j hj ↦ h.2 j (by simpa using hj) i (Finset.mem_compl.1 hi),
    fun i hi j hj ↦ h.1 j (by simpa using hj) i (Finset.mem_compl.1 hi)⟩

/-- The block `adj(ct_X(A))[X, X]` is `adj(A)[X, X]`. Replacing row `j ∈ X` of `ct_X(A)` by `eᵢ`
gives the cut-transpose of `A` with row `j` replaced by `eᵢ` (whose factor `p` vanishes at `j`),
so `det_cutTranspose` applies. -/
theorem adjugate_cutTranspose_apply_of_mem {p q u v : n → R} (h : A.IsCutFactorization X p q u v)
    {i j : n} (hi : i ∈ X) (hj : j ∈ X) :
    (A.cutTranspose X p q u v).adjugate i j = A.adjugate i j := by
  have h₁ : (A.updateRow j (Pi.single i 1)).IsCutFactorization X (Function.update p j 0) q u v := by
    refine ⟨fun k hk l hl ↦ ?_, fun k hk l hl ↦ ?_⟩
    · have hli : l ≠ i := by rintro rfl; exact hl hi
      by_cases hkj : k = j
      · subst hkj
        simp [hli]
      · simp [updateRow_ne hkj, Function.update_of_ne hkj, h.1 k hk l hl]
    · have hlj : l ≠ j := by rintro rfl; exact hl hj
      simp [updateRow_ne hlj, h.2 k hk l hl]
  have h₂ : (A.cutTranspose X p q u v).updateRow j (Pi.single i 1) =
      (A.updateRow j (Pi.single i 1)).cutTranspose X (Function.update p j 0) q u v := by
    ext k l
    by_cases hkj : k = j
    · subst hkj
      by_cases hl : l ∈ X
      · simp [cutTranspose, hj, hl]
      · have hli : l ≠ i := by rintro rfl; exact hl hi
        simp [cutTranspose, hj, hl, hli]
    · by_cases hk : k ∈ X <;> by_cases hl : l ∈ X
      · simp [cutTranspose, updateRow_ne hkj, hk, hl]
      · simp [cutTranspose, updateRow_ne hkj, hk, hl, Function.update_of_ne hkj]
      · simp [cutTranspose, updateRow_ne hkj, hk, hl]
      · have hlj : l ≠ j := by rintro rfl; exact hl hj
        simp [cutTranspose, updateRow_ne hkj, hk, hl, updateRow_ne hlj]
  rw [adjugate_apply, adjugate_apply, h₂, det_cutTranspose h₁]

/-- The block `adj(ct_X(A))[Xᶜ, Xᶜ]` is `adj(A)[Xᶜ, Xᶜ]ᵀ`: `ct_X(A)` is the transpose of
`ct_{Xᶜ}(A)`, so this is `adjugate_cutTranspose_apply_of_mem` at `Xᶜ`. -/
theorem adjugate_cutTranspose_apply_of_notMem {p q u v : n → R}
    (h : A.IsCutFactorization X p q u v) {i j : n} (hi : i ∉ X) (hj : j ∉ X) :
    (A.cutTranspose X p q u v).adjugate i j = A.adjugate j i := by
  rw [← transpose_transpose (A.cutTranspose X p q u v), ← cutTranspose_compl,
    ← adjugate_transpose, transpose_apply,
    adjugate_cutTranspose_apply_of_mem h.compl (Finset.mem_compl.2 hj) (Finset.mem_compl.2 hi)]

/-- **The adjugate of a cut-transpose** (the identity behind CGGR Lemma 2.13), over any
commutative ring: `adj(ct_X(A, p, q, u, v)) = ct_X(adj A, P, Q, U, V)`, where
`P = adj(M) p`, `Q = -adj(N)ᵀ q`, `U = -adj(N) u` and `V = adj(M)ᵀ v` (with `M = A[X]`,
`N = A[Xᶜ]`) factor the cross blocks of `adj A`. -/
theorem exists_adjugate_cutTranspose {p q u v : n → R} (h : A.IsCutFactorization X p q u v) :
    ∃ P Q U V : n → R, A.adjugate.IsCutFactorization X P Q U V ∧
      (A.cutTranspose X p q u v).adjugate = A.adjugate.cutTranspose X P Q U V := by
  set M := A.submatrix ((↑) : X → n) ((↑) : X → n) with hM
  set N := A.submatrix ((↑) : {k // k ∉ X} → n) ((↑) : {k // k ∉ X} → n) with hN
  have hctM : (A.cutTranspose X p q u v).submatrix ((↑) : X → n) ((↑) : X → n) = M := by
    ext k l
    simp [cutTranspose, M]
  have hctN : (A.cutTranspose X p q u v).submatrix ((↑) : {k // k ∉ X} → n)
      ((↑) : {k // k ∉ X} → n) = Nᵀ := by
    ext k l
    simp [cutTranspose, N, k.2, l.2]
  refine ⟨fun i ↦ if hi : i ∈ X then (M.adjugate *ᵥ fun k : X ↦ p k) ⟨i, hi⟩ else 0,
    fun j ↦ if hj : j ∈ X then 0 else -((fun k : {k // k ∉ X} ↦ q k) ᵥ* N.adjugate) ⟨j, hj⟩,
    fun j ↦ if hj : j ∈ X then 0 else -(N.adjugate *ᵥ fun k : {k // k ∉ X} ↦ u k) ⟨j, hj⟩,
    fun i ↦ if hi : i ∈ X then ((fun k : X ↦ v k) ᵥ* M.adjugate) ⟨i, hi⟩ else 0, ⟨?_, ?_⟩, ?_⟩
  · intro i hi j hj
    simp only [hi, hj, dite_true, dite_false]
    rw [adjugate_apply_of_cross_eq_mul h.1 hi hj]
    ring
  · intro i hi j hj
    simp only [hi, hj, dite_true, dite_false]
    rw [adjugate_apply_of_cross_eq_mul' h.2 hi hj]
    ring
  · ext i j
    by_cases hi : i ∈ X <;> by_cases hj : j ∈ X
    · simp [cutTranspose, hi, hj, adjugate_cutTranspose_apply_of_mem h hi hj]
    · have hct : ∀ k ∈ X, ∀ l ∉ X, A.cutTranspose X p q u v k l = p k * u l :=
        fun k hk l hl ↦ by simp [cutTranspose, hk, hl]
      rw [adjugate_apply_of_cross_eq_mul hct hi hj, hctM, hctN, ← adjugate_transpose,
        vecMul_transpose]
      simp [cutTranspose, hi, hj]
    · have hct : ∀ k ∈ X, ∀ l ∉ X, A.cutTranspose X p q u v l k = q l * v k :=
        fun k hk l hl ↦ by simp [cutTranspose, hk, hl]
      rw [adjugate_apply_of_cross_eq_mul' hct hj hi, hctM, hctN, ← adjugate_transpose,
        mulVec_transpose]
      simp [cutTranspose, hi, hj]
    · simp [cutTranspose, hi, hj, adjugate_cutTranspose_apply_of_notMem h hi hj]

end Matrix
