/-
Copyright (c) 2026 University of Washington Math AI Lab. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import DetPoly.Loewy.SForm
public import DetPoly.CGGR.GenericDiagonal

/-!
# Bad indices (Loewy, Lemma 6 and Remark A.3)

For `G = (A + X)^adj` over `𝔽(x)`, Loewy's Lemma 6 says that if the principal submatrix `G(i)` has
a cut, then `i` is a *bad index* of `A` (Remark A.3): there is a partition `α ⊔ β` of the other
indices, both of size `≥ 2`, with

* (type 1) `rank A[{i} ∪ α, β] ≤ 1` and `rank A[{i} ∪ β, α] ≤ 1`, or
* (type 2) `rank A[β, {i} ∪ α] ≤ 1` and `rank A[α, {i} ∪ β] ≤ 1`.

Loewy writes `= 1`; for irreducible `A` these blocks are nonzero, and `≤ 1` is what is used.
-/

@[expose] public section

namespace Matrix

namespace Loewy

open Finset

variable {K m : Type*} [Field K] [Fintype m] [DecidableEq m]

/-- `i` is a bad index of `A` (Loewy, Remark A.3). -/
def IsBad (A : Matrix m m K) (i : m) : Prop :=
  ∃ α β : Finset m, Disjoint α β ∧ α ∪ β = {i}ᶜ ∧ 2 ≤ α.card ∧ 2 ≤ β.card ∧
    (((A.finsetSubmatrix (insert i α) β).rank ≤ 1 ∧
        (A.finsetSubmatrix (insert i β) α).rank ≤ 1) ∨
      ((A.finsetSubmatrix β (insert i α)).rank ≤ 1 ∧
        (A.finsetSubmatrix α (insert i β)).rank ≤ 1))

section Helpers

omit [Fintype m] [DecidableEq m] in
theorem rank_finsetSubmatrix_le_one_iff {A : Matrix m m K} {S T : Finset m} :
    (A.finsetSubmatrix S T).rank ≤ 1 ↔ A.RankOneOn S T := by
  rw [rank_le_one_iff_mul_eq_mul]
  constructor
  · intro h i hi k hk j hj l hl
    exact h ⟨i, hi⟩ ⟨k, hk⟩ ⟨j, hj⟩ ⟨l, hl⟩
  · rintro h ⟨i, hi⟩ ⟨k, hk⟩ ⟨j, hj⟩ ⟨l, hl⟩
    exact h i hi k hk j hj l hl

omit [Fintype m] [DecidableEq m] in
theorem genericMap_ne_genericDiag (i : m) (c : K) : genericMap K m c ≠ genericDiag K m i := by
  simp only [genericMap, genericDiag, RingHom.comp_apply]
  intro h
  have := congrArg MvPolynomial.totalDegree (IsFractionRing.injective _ (genericField K m) h)
  rw [MvPolynomial.totalDegree_C, MvPolynomial.totalDegree_X] at this
  exact zero_ne_one this

omit [Fintype m] in
theorem genericCharmatrix_apply_ne (A : Matrix m m K) {j l : m} (h : j ≠ l) :
    A.genericCharmatrix j l = genericMap K m (A j l) := by
  simp [genericCharmatrix, h]

omit [Fintype m] in
theorem genericCharmatrix_apply_self (A : Matrix m m K) (i : m) :
    A.genericCharmatrix i i = genericMap K m (A i i) + genericDiag K m i := by
  simp [genericCharmatrix]

omit [Fintype m] in
/-- **Pivoting at a generic diagonal entry.** If the block `φ × ψ` of the Schur complement of
`A + X` at `i` has rank at most one, then `i` can be added to one side of the block of `A`:
`rank A[φ, ψ ∪ {i}] ≤ 1` or `rank A[φ ∪ {i}, ψ] ≤ 1`. -/
theorem rankOneOn_extend_of_pivot {A : Matrix m m K} {i : m} {φ ψ : Finset m} (hφ : i ∉ φ)
    (hψ : i ∉ ψ) (hd : Disjoint φ ψ) (h : (pivotAt A.genericCharmatrix i).RankOneOn φ ψ) :
    A.RankOneOn φ (insert i ψ) ∨ A.RankOneOn (insert i φ) ψ := by
  have ht := fun c ↦ genericMap_ne_genericDiag (K := K) i c
  have hent : ∀ j ∈ φ, ∀ l ∈ ψ, pivotAt A.genericCharmatrix i j l =
      genericMap K m (A j l) - genericMap K m (A j i) * genericMap K m (A i l) /
        (genericMap K m (A i i) + genericDiag K m i) := by
    intro j hj l hl
    have hjl : j ≠ l := fun e ↦ disjoint_left.1 hd hj (e ▸ hl)
    have hji : j ≠ i := fun e ↦ hφ (e ▸ hj)
    have hli : l ≠ i := fun e ↦ hψ (e ▸ hl)
    simp only [pivotAt, of_apply, genericCharmatrix_apply_ne A hjl,
      genericCharmatrix_apply_ne A hji, genericCharmatrix_apply_ne A (Ne.symm hli),
      genericCharmatrix_apply_self]
  have hm : ∀ j ∈ (↑φ : Set m), ∀ k ∈ (↑φ : Set m), ∀ l ∈ (↑ψ : Set m), ∀ l' ∈ (↑ψ : Set m),
      A j l * A k l' = A j l' * A k l ∧
        A j l * A k i * A i l' + A j i * A i l * A k l' =
          A j l' * A k i * A i l + A j i * A i l' * A k l := by
    intro j hj k hk l hl l' hl'
    have := h j hj k hk l hl l' hl'
    rw [hent j hj l hl, hent k hk l' hl', hent j hj l' hl', hent k hk l hl] at this
    exact minor_split (genericMap K m) ht (A i i) _ _ _ _ _ _ _ _ this
  have h0 : Rank1On (fun j l ↦ A j l) (↑φ : Set m) (↑ψ : Set m) :=
    fun j hj k hk l hl l' hl' ↦ (hm j hj k hk l hl l' hl').1
  rcases rankOne_extend (M := fun j l ↦ A j l) (u := fun j ↦ A j i) (w := fun l ↦ A i l) h0
      (fun j hj k hk l hl l' hl' ↦ (hm j hj k hk l hl l' hl').2) with hcol | hrow
  · left
    have := h0.insert_col (o₀ := i) hcol
    intro j hj k hk l hl l' hl'
    exact this j hj k hk l (by simpa using hl) l' (by simpa using hl')
  · right
    have := h0.insert_row (i₀ := i) hrow
    intro j hj k hk l hl l' hl'
    exact this j (by simpa using hj) k (by simpa using hk) l hl l' hl'

end Helpers

/-- **Loewy, Lemma 6.** If `A` has no cut and `G(i)` has a cut, where `G = (A + X)^adj`, then
`i` is a bad index of `A`.

Unlike Loewy, we do not use Hartfiel–Loewy's Theorem 2 (a determinantal Frobenius–König theorem):
`G(i)` is `det (A + X)` times the inverse of the Schur complement `C` of `A + X` at `i`, so by the
nullity theorem `C` has the same cuts as `G(i)`. The cross blocks of `C` are
`A[φ, ψ] - A[φ, i] A[i, ψ] / (aᵢᵢ + xᵢ)`, and `rankOneOn_extend_of_pivot` adds `i` to one side
of each. The two mixed cases would be cuts of `A`. -/
theorem isBad_of_hasCut {A : Matrix m m K} (hX : ∀ X, ¬ A.HasCut X) {i : m}
    {X : Finset ↥({i}ᶜ : Finset m)}
    (h : (A.genericCharmatrix.adjugate.principalSubmatrix {i}ᶜ).HasCut X) : IsBad A i := by
  set M := A.genericCharmatrix with hMdef
  have hM : IsUnit M.det := isUnit_det_genericCharmatrix A
  have hii : M i i ≠ 0 := by
    rw [hMdef, genericCharmatrix_apply_self]
    intro h0
    exact genericMap_ne_genericDiag i (-(A i i)) (by rw [map_neg]; linear_combination -h0)
  set C := (pivotAt M i).principalSubmatrix ({i}ᶜ : Finset m) with hC
  set G' := M.adjugate.principalSubmatrix ({i}ᶜ : Finset m) with hG'
  -- `C * G(i) = det M • 1`
  have hCG : C * G' =
      M.det • (1 : Matrix ↥({i}ᶜ : Finset m) ↥({i}ᶜ : Finset m) (genericField K m)) := by
    ext ⟨j, hj⟩ ⟨k, hk⟩
    have hki : k ≠ i := by simpa using hk
    have h1 := congrFun (congrFun (mul_adjugate M) j) k
    have h2 := congrFun (congrFun (mul_adjugate M) i) k
    simp only [mul_apply, smul_apply, one_apply, smul_eq_mul] at h1 h2
    rw [ite_eq_right_iff.2 (fun h' ↦ absurd h' (Ne.symm hki)), mul_zero] at h2
    simp only [C, G', mul_apply, submatrix_apply, smul_apply, one_apply, Subtype.mk.injEq,
      smul_eq_mul]
    rw [Finset.sum_coe_sort ({i}ᶜ : Finset m) (fun l ↦ pivotAt M i j l * M.adjugate l k)]
    rw [Finset.sum_subset (subset_univ ({i}ᶜ : Finset m)) (fun l _ hl ↦ by
      have : l = i := by simpa using hl
      rw [this, pivotAt_col _ hii, zero_mul])]
    have expand : ∀ l, pivotAt M i j l * M.adjugate l k =
        M j l * M.adjugate l k - M j i / M i i * (M i l * M.adjugate l k) := by
      intro l
      simp only [pivotAt, of_apply]
      ring
    rw [Finset.sum_congr rfl (fun l _ ↦ expand l), Finset.sum_sub_distrib, ← Finset.mul_sum,
      h1, h2, mul_zero, sub_zero]
  have hCinv : C * ((M.det)⁻¹ • G') = 1 := by
    rw [Matrix.mul_smul, hCG, smul_smul, inv_mul_cancel₀ hM.ne_zero, one_smul]
  have hCu : IsUnit C.det := isUnit_det_of_right_inverse hCinv
  have hGC : G' = M.det • C⁻¹ := by
    rw [inv_eq_right_inv hCinv, smul_smul, mul_inv_cancel₀ hM.ne_zero, one_smul]
  have hrank (Y : Finset ↥({i}ᶜ : Finset m)) :
      (G'.finsetSubmatrix Y Yᶜ).rank = (C.finsetSubmatrix Y Yᶜ).rank := by
    rw [hGC, ← rank_finsetSubmatrix_inv hCu Y]
    exact rank_smul_of_mem_nonZeroDivisors _ (mem_nonZeroDivisors_of_ne_zero hM.ne_zero)
  have hCX : C.HasCut X := by
    obtain ⟨h1, h2, h3, h4⟩ := h
    refine ⟨h1, h2, ?_, ?_⟩
    · rwa [← hrank X]
    · have := hrank Xᶜ
      rw [compl_compl] at this
      rwa [← this]
  rw [hasCut_iff_rankOneOn] at hCX
  obtain ⟨hX₁, hX₂, hfwd, hbwd⟩ := hCX
  -- back to `m`
  set e : ↥({i}ᶜ : Finset m) ↪ m := Function.Embedding.subtype _
  set φ := X.map e with hφ
  set ψ := Xᶜ.map e with hψ
  have hfwd' : (pivotAt M i).RankOneOn φ ψ := rankOneOn_submatrix_iff.1 hfwd
  have hbwd' : (pivotAt M i).RankOneOn ψ φ :=
    rankOneOn_transpose.1 (rankOneOn_submatrix_iff (M := (pivotAt M i)ᵀ).1 hbwd)
  have hiφ : i ∉ φ := by
    simp only [φ, mem_map]
    rintro ⟨⟨x, hx⟩, -, hxi⟩
    simp only [e, Function.Embedding.subtype_apply] at hxi
    simp [hxi] at hx
  have hiψ : i ∉ ψ := by
    simp only [ψ, mem_map]
    rintro ⟨⟨x, hx⟩, -, hxi⟩
    simp only [e, Function.Embedding.subtype_apply] at hxi
    simp [hxi] at hx
  have hdisj : Disjoint φ ψ := by
    rw [disjoint_left]
    simp only [φ, ψ, mem_map, mem_compl]
    rintro _ ⟨x, hx, rfl⟩ ⟨y, hy, hxy⟩
    exact hy (e.injective hxy ▸ hx)
  have hmem : ∀ x, x ≠ i → x ∈ φ ∨ x ∈ ψ := by
    intro x hx
    have hxU : x ∈ ({i}ᶜ : Finset m) := by simpa using hx
    by_cases hX' : (⟨x, hxU⟩ : ↥({i}ᶜ : Finset m)) ∈ X
    · exact .inl (mem_map.2 ⟨_, hX', rfl⟩)
    · exact .inr (mem_map.2 ⟨_, mem_compl.2 hX', rfl⟩)
  have hunion : φ ∪ ψ = {i}ᶜ := by
    ext x
    simp only [mem_union, mem_compl, mem_singleton]
    constructor
    · rintro (hx | hx) rfl
      · exact hiφ hx
      · exact hiψ hx
    · exact hmem x
  have hφc : φᶜ = insert i ψ := by
    ext x
    simp only [mem_compl, mem_insert]
    constructor
    · intro hx
      by_cases hxi : x = i
      · exact .inl hxi
      · exact .inr ((hmem x hxi).resolve_left hx)
    · rintro (rfl | hx)
      · exact hiφ
      · exact fun hx' ↦ disjoint_left.1 hdisj hx' hx
  have hiφc : (insert i φ)ᶜ = ψ := by
    ext x
    simp only [mem_compl, mem_insert, not_or]
    constructor
    · rintro ⟨hxi, hx⟩
      exact (hmem x hxi).resolve_left hx
    · intro hx
      exact ⟨fun h' ↦ hiψ (h' ▸ hx), fun hx' ↦ disjoint_left.1 hdisj hx' hx⟩
  have hcφ : φ.card = X.card := card_map _
  have hcψ : ψ.card = Xᶜ.card := card_map _
  rcases rankOneOn_extend_of_pivot hiφ hiψ hdisj hfwd' with hf | hf <;>
  rcases rankOneOn_extend_of_pivot hiψ hiφ hdisj.symm hbwd' with hb | hb
  · -- type 2
    refine ⟨φ, ψ, hdisj, hunion, hcφ ▸ hX₁, hcψ ▸ hX₂, .inr ⟨?_, ?_⟩⟩ <;>
      rw [rank_finsetSubmatrix_le_one_iff] <;> assumption
  · -- `φ` would be a cut
    exfalso
    apply hX φ
    rw [hasCut_iff_rankOneOn, hφc, rankOneOn_transpose]
    refine ⟨hcφ ▸ hX₁, ?_, hf, hb⟩
    rw [card_insert_of_notMem hiψ]
    omega
  · -- `insert i φ` would be a cut
    exfalso
    apply hX (insert i φ)
    rw [hasCut_iff_rankOneOn, hiφc, rankOneOn_transpose]
    refine ⟨?_, hcψ ▸ hX₂, hf, hb⟩
    rw [card_insert_of_notMem hiφ]
    omega
  · -- type 1
    refine ⟨φ, ψ, hdisj, hunion, hcφ ▸ hX₁, hcψ ▸ hX₂, .inl ⟨?_, ?_⟩⟩ <;>
      rw [rank_finsetSubmatrix_le_one_iff] <;> assumption

end Loewy

end Matrix
