/-
Copyright (c) 2026 University of Washington Math AI Lab. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import DetPoly.CGGR.AdjugateCut
public import DetPoly.CGGR.Invariance

/-!
# Cut calculus (CGGR Section 3, generic part)

Tools for the induction of CGGR Section 3, for matrices with nonzero off-diagonal entries:

* `RankOneOn M X Y`: the block `M[X, Y]` has vanishing `2 × 2` minors. `rankOneOn_of_pivot`
  needs these only through one fixed nonzero entry, and `RankOneOn.union` glues two blocks that
  share a column.
* `HasCutIn A U X`: `X` is a cut of the principal submatrix `A[U]`, stated on the ambient index
  type. `hasCut_principalSubmatrix_iff` translates it to `HasCut` on `↥U`, and
  `hasCut_iff_hasCutIn` identifies `HasCutIn A univ` with `HasCut A`.
* CGGR Lemma 3.2: `HasCut.cutTranspose_of_nested` (a cut nested with `X` stays a cut of `ct_X(A)`)
  and `HasCut.cutTranspose_symmDiff` (a cut `T` crossing `X` becomes `T ∆ X`).
* CGGR Lemma 3.4: `hasCut_of_hasCutIn_insert`. With minimality it shows that `A[S + u]` has no
  cut for a minimal cut `S` (`IsMinimalCut.not_hasCutIn_insert`).
* Cut-transposes: `cutTranspose_transpose`, `IsCutFactorization.cutTranspose_cutTranspose` (the
  involution), `OffDiagNeZero.cutTranspose`, `DiagEquivalent.cutTranspose`.
* Cycles: `DiagEquivalent.cycle_eq` turns a diagonal equivalence of principal submatrices into
  equal 3-cycle products, and `cycle_cutTranspose_left`/`_right` compute the 3-cycles of a
  cut-transpose.
-/

@[expose] public section

namespace Matrix

variable {𝕂 n m : Type*} [Field 𝕂]

/-! ### Rank-one blocks -/

section RankOneOn

/-- The block `M[X, Y]` has vanishing `2 × 2` minors, i.e. rank at most one. -/
def RankOneOn (M : Matrix n n 𝕂) (X Y : Finset n) : Prop :=
  ∀ i ∈ X, ∀ k ∈ X, ∀ j ∈ Y, ∀ l ∈ Y, M i j * M k l = M i l * M k j

variable {M : Matrix n n 𝕂} {X Y X' Y' : Finset n}

theorem RankOneOn.mono (h : M.RankOneOn X Y) (hX : X' ⊆ X) (hY : Y' ⊆ Y) : M.RankOneOn X' Y' :=
  fun i hi k hk j hj l hl ↦ h i (hX hi) k (hX hk) j (hY hj) l (hY hl)

theorem rankOneOn_transpose : Mᵀ.RankOneOn X Y ↔ M.RankOneOn Y X := by
  constructor <;> intro h i hi k hk j hj l hl
  · have := h j hj l hl i hi k hk
    simp only [transpose_apply] at this
    linear_combination this
  · have := h j hj l hl i hi k hk
    simp only [transpose_apply]
    linear_combination this

/-- **Pivot criterion.** A block has rank at most one as soon as its `2 × 2` minors through one
fixed nonzero entry `M k₀ l₀` vanish. -/
theorem rankOneOn_of_pivot {k₀ l₀ : n} (h₀ : M k₀ l₀ ≠ 0)
    (h : ∀ i ∈ X, ∀ j ∈ Y, M i j * M k₀ l₀ = M i l₀ * M k₀ j) : M.RankOneOn X Y := by
  intro i hi k hk j hj l hl
  apply mul_right_cancel₀ (mul_ne_zero h₀ h₀)
  linear_combination (M k l * M k₀ l₀) * h i hi j hj + (M i l₀ * M k₀ j) * h k hk l hl -
    (M k j * M k₀ l₀) * h i hi l hl - (M i l₀ * M k₀ l) * h k hk j hj

/-- Two rank-one blocks with the same rows that share a column with a nonzero entry glue to a
rank-one block. -/
theorem RankOneOn.union {Y₁ Y₂ : Finset n} [DecidableEq n] {k₀ t : n} (hk : k₀ ∈ X)
    (ht₁ : t ∈ Y₁) (ht₂ : t ∈ Y₂) (h₀ : M k₀ t ≠ 0) (h₁ : M.RankOneOn X Y₁)
    (h₂ : M.RankOneOn X Y₂) : M.RankOneOn X (Y₁ ∪ Y₂) :=
  rankOneOn_of_pivot h₀ fun i hi j hj ↦ by
    rcases Finset.mem_union.1 hj with hj | hj
    · exact h₁ i hi k₀ hk j hj t ht₁
    · exact h₂ i hi k₀ hk j hj t ht₂

theorem rankOneOn_submatrix_iff {e : m ↪ n} {X Y : Finset m} :
    (M.submatrix e e).RankOneOn X Y ↔ M.RankOneOn (X.map e) (Y.map e) := by
  simp only [RankOneOn, Finset.forall_mem_map, submatrix_apply]

end RankOneOn

/-! ### Cuts of principal submatrices -/

section HasCutIn

variable [DecidableEq n] {A B M : Matrix n n 𝕂} {U V X Y : Finset n}

/-- `X` is a cut of the principal submatrix `A[U]`, stated on the ambient index type. -/
def HasCutIn (A : Matrix n n 𝕂) (U X : Finset n) : Prop :=
  X ⊆ U ∧ 2 ≤ X.card ∧ 2 ≤ (U \ X).card ∧ A.RankOneOn X (U \ X) ∧ Aᵀ.RankOneOn X (U \ X)

theorem hasCutIn_transpose : Aᵀ.HasCutIn U X ↔ A.HasCutIn U X := by
  simp only [HasCutIn, transpose_transpose]
  tauto

/-- The complement of a cut (inside `U`) is a cut. -/
theorem HasCutIn.compl (h : A.HasCutIn U X) : A.HasCutIn U (U \ X) := by
  obtain ⟨hXU, h₁, h₂, h₃, h₄⟩ := h
  refine ⟨Finset.sdiff_subset, h₂, ?_, ?_, ?_⟩ <;> rw [Finset.sdiff_sdiff_eq_self hXU]
  · exact h₁
  · exact rankOneOn_transpose.1 h₄
  · exact rankOneOn_transpose.2 h₃

/-- A cut of `A[U]` restricts to a cut of `A[V]` for `V ⊆ U`, if both sides keep two elements. -/
theorem HasCutIn.restrict (h : A.HasCutIn U X) (hVU : V ⊆ U) (h₁ : 2 ≤ (X ∩ V).card)
    (h₂ : 2 ≤ (V \ X).card) : A.HasCutIn V (X ∩ V) := by
  have hsd : V \ (X ∩ V) = V \ X := by
    ext x
    simp only [Finset.mem_sdiff, Finset.mem_inter]
    tauto
  have hsub : V \ X ⊆ U \ X := Finset.sdiff_subset_sdiff hVU le_rfl
  refine ⟨Finset.inter_subset_right, h₁, hsd ▸ h₂, ?_, ?_⟩ <;> rw [hsd]
  · exact h.2.2.2.1.mono Finset.inter_subset_left hsub
  · exact h.2.2.2.2.mono Finset.inter_subset_left hsub

/-- **Pivot criterion for cuts.** -/
theorem hasCutIn_of_pivot (hXU : X ⊆ U) (h₁ : 2 ≤ X.card) (h₂ : 2 ≤ (U \ X).card) {k l : n}
    (h₀ : M k l ≠ 0) (h₀' : M l k ≠ 0)
    (hr : ∀ i ∈ X, ∀ j ∈ U \ X, M i j * M k l = M i l * M k j)
    (hc : ∀ i ∈ X, ∀ j ∈ U \ X, M j i * M l k = M l i * M j k) : M.HasCutIn U X :=
  ⟨hXU, h₁, h₂, rankOneOn_of_pivot h₀ hr,
    rankOneOn_of_pivot (k₀ := k) (l₀ := l) (by simpa using h₀') (by simpa using hc)⟩

theorem hasCutIn_submatrix_iff [DecidableEq m] {e : m ↪ n} {U X : Finset m} :
    (A.submatrix e e).HasCutIn U X ↔ A.HasCutIn (U.map e) (X.map e) := by
  simp only [HasCutIn, Finset.map_subset_map, Finset.card_map, ← Finset.map_sdiff,
    transpose_submatrix, rankOneOn_submatrix_iff]

variable [Fintype n]

/-- Cuts in terms of rank-one blocks. -/
theorem hasCut_iff_rankOneOn :
    A.HasCut X ↔ 2 ≤ X.card ∧ 2 ≤ Xᶜ.card ∧ A.RankOneOn X Xᶜ ∧ Aᵀ.RankOneOn X Xᶜ := by
  rw [hasCut_iff_cross]
  simp only [RankOneOn, Finset.mem_compl, transpose_apply]
  refine and_congr_right' (and_congr_right' (and_congr_right'
    ⟨fun h i hi k hk j hj l hl ↦ ?_, fun h i hi k hk j hj l hl ↦ ?_⟩))
  · rw [h i hi k hk j hj l hl, mul_comm]
  · rw [h i hi k hk j hj l hl, mul_comm]

/-- A cut is a cut of `A[univ]`. -/
theorem hasCut_iff_hasCutIn : A.HasCut X ↔ A.HasCutIn Finset.univ X := by
  rw [hasCut_iff_rankOneOn, HasCutIn, ← Finset.compl_eq_univ_sdiff]
  simp only [Finset.subset_univ, true_and]

theorem hasCut_transpose_iff : Aᵀ.HasCut X ↔ A.HasCut X := by
  rw [hasCut_iff_hasCutIn, hasCut_iff_hasCutIn, hasCutIn_transpose]

omit [Fintype n] [DecidableEq n] in
theorem univ_map_subtype_eq (U : Finset n) :
    (Finset.univ : Finset U).map (Function.Embedding.subtype (· ∈ U)) = U := by
  ext x
  simp

omit [Fintype n] in
/-- Cuts of a principal submatrix, on the ambient index type. -/
theorem hasCut_principalSubmatrix_iff {X : Finset U} :
    (A.principalSubmatrix U).HasCut X ↔
      A.HasCutIn U (X.map (Function.Embedding.subtype (· ∈ U))) := by
  rw [hasCut_iff_hasCutIn]
  have h := hasCutIn_submatrix_iff (A := A) (e := Function.Embedding.subtype (· ∈ U))
    (U := Finset.univ) (X := X)
  rw [univ_map_subtype_eq] at h
  exact h

omit [Fintype n] in
theorem hasCutIn_iff_hasCut_principalSubmatrix (hYU : Y ⊆ U) :
    A.HasCutIn U Y ↔ (A.principalSubmatrix U).HasCut (Y.subtype (· ∈ U)) := by
  rw [hasCut_principalSubmatrix_iff, Finset.subtype_map, Finset.filter_true_of_mem hYU]

/-- A factorization of the cross blocks gives a cut. -/
theorem IsCutFactorization.hasCut {p q u v : n → 𝕂} (h : A.IsCutFactorization X p q u v)
    (h₁ : 2 ≤ X.card) (h₂ : 2 ≤ Xᶜ.card) : A.HasCut X := by
  refine hasCut_iff_cross.2 ⟨h₁, h₂, fun i hi k hk j hj l hl ↦ ?_, fun i hi k hk j hj l hl ↦ ?_⟩
  · rw [h.1 i hi j hj, h.1 k hk l hl, h.1 i hi l hl, h.1 k hk j hj]
    ring
  · rw [h.2 i hi j hj, h.2 k hk l hl, h.2 k hk j hj, h.2 i hi l hl]
    ring

theorem DiagEquivalent.hasCut_iff (h : DiagEquivalent A B) : A.HasCut X ↔ B.HasCut X := by
  rcases h with h | h
  · exact h.hasCut_iff
  · rw [h.hasCut_iff, hasCut_transpose_iff]

end HasCutIn

/-! ### Cut-transposes -/

section CutTranspose

variable [DecidableEq n] {R : Type*} [CommRing R] {A : Matrix n n R} {X : Finset n}
  {p q u v : n → R}

/-- The factors of `ct_X(A)` are those of `A` with `q` and `u` swapped. -/
theorem isCutFactorization_cutTranspose (A : Matrix n n R) (X : Finset n) (p q u v : n → R) :
    (A.cutTranspose X p q u v).IsCutFactorization X p u q v :=
  ⟨fun i hi j hj ↦ by simp [cutTranspose, hi, hj], fun i hi j hj ↦ by simp [cutTranspose, hi, hj]⟩

/-- Transposing swaps the roles of the factors. -/
theorem cutTranspose_transpose (A : Matrix n n R) (X : Finset n) (p q u v : n → R) :
    Aᵀ.cutTranspose X v u q p = (A.cutTranspose X p q u v)ᵀ := by
  ext i j
  by_cases hi : i ∈ X <;> by_cases hj : j ∈ X <;> simp [cutTranspose, hi, hj, mul_comm]

omit [DecidableEq n] in
theorem IsCutFactorization.transpose (h : A.IsCutFactorization X p q u v) :
    Aᵀ.IsCutFactorization X v u q p :=
  ⟨fun i hi j hj ↦ by rw [transpose_apply, h.2 i hi j hj, mul_comm],
    fun i hi j hj ↦ by rw [transpose_apply, h.1 i hi j hj, mul_comm]⟩

/-- Cut-transposing twice (with the factors of `ct_X(A)`) gives back `A`. -/
theorem IsCutFactorization.cutTranspose_cutTranspose (h : A.IsCutFactorization X p q u v) :
    (A.cutTranspose X p q u v).cutTranspose X p u q v = A := by
  ext i j
  by_cases hi : i ∈ X <;> by_cases hj : j ∈ X
  · simp [cutTranspose, hi, hj]
  · simp [cutTranspose, hi, hj, h.1 i hi j hj]
  · simp [cutTranspose, hi, hj, h.2 j hj i hi]
  · simp [cutTranspose, hi, hj]

end CutTranspose

section OffDiag

variable [DecidableEq n] {A A' B : Matrix n n 𝕂} {X : Finset n} {p q u v : n → 𝕂}

omit [DecidableEq n] in
theorem OffDiagNeZero.transpose (hA : A.OffDiagNeZero) : Aᵀ.OffDiagNeZero :=
  fun i j hij ↦ hA j i hij.symm

omit [DecidableEq n] in
theorem OffDiagNeZero.submatrix (hA : A.OffDiagNeZero) (e : m ↪ n) :
    (A.submatrix e e).OffDiagNeZero :=
  fun i j hij ↦ hA (e i) (e j) (e.injective.ne hij)

omit [DecidableEq n] in
theorem OffDiagNeZero.principalSubmatrix (hA : A.OffDiagNeZero) (U : Finset n) :
    (A.principalSubmatrix U).OffDiagNeZero :=
  hA.submatrix (Function.Embedding.subtype _)

/-- A cut-transpose of a matrix with nonzero off-diagonal entries has nonzero off-diagonal
entries. -/
theorem OffDiagNeZero.cutTranspose (hA : A.OffDiagNeZero) (h : A.IsCutFactorization X p q u v) :
    (A.cutTranspose X p q u v).OffDiagNeZero := by
  intro i j hij
  by_cases hi : i ∈ X <;> by_cases hj : j ∈ X <;>
    simp only [Matrix.cutTranspose, hi, hj, ite_true, ite_false]
  · exact hA i j hij
  · have h₁ := hA i j hij
    have h₂ := hA j i hij.symm
    rw [h.1 i hi j hj] at h₁
    rw [h.2 i hi j hj] at h₂
    exact mul_ne_zero (left_ne_zero_of_mul h₁) (left_ne_zero_of_mul h₂)
  · have h₁ := hA j i hij.symm
    have h₂ := hA i j hij
    rw [h.1 j hj i hi] at h₁
    rw [h.2 j hj i hi] at h₂
    exact mul_ne_zero (right_ne_zero_of_mul h₁) (right_ne_zero_of_mul h₂)
  · exact hA j i hij.symm

variable [Fintype n]

omit [Fintype n] in
/-- Principal minor equivalence propagates nonzero off-diagonal entries, through the 2-cycles. -/
theorem OffDiagNeZero.of_principalMinorEquivalent (hA : A.OffDiagNeZero)
    (h : A.PrincipalMinorEquivalent B) : B.OffDiagNeZero := by
  intro i j hij h0
  have := h {i, j}
  rw [det_principalSubmatrix_pair _ hij, det_principalSubmatrix_pair _ hij, h0, zero_mul,
    sub_zero] at this
  have hii : A i i = B i i := by simpa only [det_principalSubmatrix_singleton] using h {i}
  have hjj : A j j = B j j := by simpa only [det_principalSubmatrix_singleton] using h {j}
  rw [hii, hjj, sub_eq_self] at this
  exact mul_ne_zero (hA i j hij) (hA j i hij.symm) this

omit [Fintype n] in
theorem PrincipalMinorEquivalent.diag_eq (h : A.PrincipalMinorEquivalent B) (i : n) :
    A i i = B i i := by
  simpa only [det_principalSubmatrix_singleton] using h {i}

omit [Fintype n] in
theorem PrincipalMinorEquivalent.mul_eq (h : A.PrincipalMinorEquivalent B) (i j : n) :
    A i j * A j i = B i j * B j i := by
  rcases eq_or_ne i j with rfl | hij
  · rw [h.diag_eq]
  have := h {i, j}
  rw [det_principalSubmatrix_pair _ hij, det_principalSubmatrix_pair _ hij, h.diag_eq,
    h.diag_eq] at this
  linear_combination -this

omit [Fintype n] in
theorem PrincipalMinorEquivalent.transpose_right (h : A.PrincipalMinorEquivalent B) :
    A.PrincipalMinorEquivalent Bᵀ := fun S ↦ by
  rw [h S]
  exact (det_transpose (B.principalSubmatrix S)).symm

/-- Cut-transposes respect diagonal equivalence. -/
theorem DiagEquivalent.cutTranspose {p' q' u' v' : n → 𝕂} (hd : DiagEquivalent A' A)
    (hA : A.OffDiagNeZero) (hX : X.Nonempty) (hXc : Xᶜ.Nonempty)
    (hf' : A'.IsCutFactorization X p' q' u' v') (hf : A.IsCutFactorization X p q u v) :
    DiagEquivalent (A'.cutTranspose X p' q' u' v') (A.cutTranspose X p q u v) := by
  rcases hd with hd | hd
  · exact .inl (hd.cutTranspose hA.isIrred hX hXc hf' hf)
  · refine .inr ?_
    rw [← cutTranspose_transpose]
    exact hd.cutTranspose hA.transpose.isIrred hX hXc hf' hf.transpose

end OffDiag

/-! ### CGGR Lemma 3.2 -/

section Lemma32

variable [Fintype n] [DecidableEq n] {A : Matrix n n 𝕂} {X Y T : Finset n} {p q u v : n → 𝕂}

/-- CGGR Lemma 3.2(1), one block: a cut `Y ⊆ X` keeps its top-right block rank one in
`ct_X(A)`. -/
theorem rankOneOn_cutTranspose_of_subset (hA : A.OffDiagNeZero)
    (hf : A.IsCutFactorization X p q u v) (hXc : Xᶜ.Nonempty) (hY : A.RankOneOn Y Yᶜ)
    (hYX : Y ⊆ X) (hYne : Y.Nonempty) : (A.cutTranspose X p q u v).RankOneOn Y Yᶜ := by
  obtain ⟨k₀, hk₀⟩ := hYne
  obtain ⟨l₀, hl₀⟩ := hXc
  rw [Finset.mem_compl] at hl₀
  have hk₀X := hYX hk₀
  have hkl : k₀ ≠ l₀ := fun h ↦ hl₀ (h ▸ hk₀X)
  have hA₁ := hA k₀ l₀ hkl
  have hA₂ := hA l₀ k₀ hkl.symm
  rw [hf.1 k₀ hk₀X l₀ hl₀] at hA₁
  rw [hf.2 k₀ hk₀X l₀ hl₀] at hA₂
  have hq : q l₀ ≠ 0 := right_ne_zero_of_mul hA₁
  refine rankOneOn_of_pivot (k₀ := k₀) (l₀ := l₀) ?_ fun i hi j hj ↦ ?_
  · simp only [cutTranspose, hk₀X, hl₀, ite_true, ite_false]
    exact mul_ne_zero (left_ne_zero_of_mul hA₁) (left_ne_zero_of_mul hA₂)
  have hiX := hYX hi
  by_cases hjX : j ∈ X
  · simp only [cutTranspose, hiX, hjX, hk₀X, hl₀, ite_true, ite_false]
    have e := hY i hi k₀ hk₀ j hj l₀ (Finset.mem_compl.2 fun h ↦ hl₀ (hYX h))
    rw [hf.1 k₀ hk₀X l₀ hl₀, hf.1 i hiX l₀ hl₀] at e
    apply mul_left_cancel₀ hq
    linear_combination u l₀ * e
  · simp only [cutTranspose, hiX, hjX, hk₀X, hl₀, ite_true, ite_false]
    ring

/-- CGGR Lemma 3.2(1) for `Y ⊆ X`. -/
theorem HasCut.cutTranspose_of_subset (hY : A.HasCut Y) (hA : A.OffDiagNeZero) (hX : A.HasCut X)
    (hf : A.IsCutFactorization X p q u v) (hYX : Y ⊆ X) :
    (A.cutTranspose X p q u v).HasCut Y := by
  rw [hasCut_iff_rankOneOn] at hY ⊢
  obtain ⟨h₁, h₂, h₃, h₄⟩ := hY
  have hYne : Y.Nonempty := Finset.card_pos.1 (by omega)
  refine ⟨h₁, h₂, rankOneOn_cutTranspose_of_subset hA hf hX.compl_nonempty h₃ hYX hYne, ?_⟩
  rw [← cutTranspose_transpose]
  exact rankOneOn_cutTranspose_of_subset hA.transpose hf.transpose hX.compl_nonempty h₄ hYX hYne

/-- **CGGR Lemma 3.2(1).** A cut nested with `X` (inside `X` or inside `Xᶜ`; the other two
cases are the complements) is a cut of `ct_X(A)`. -/
theorem HasCut.cutTranspose_of_nested (hY : A.HasCut Y) (hA : A.OffDiagNeZero) (hX : A.HasCut X)
    (hf : A.IsCutFactorization X p q u v) (hYX : Y ⊆ X ∨ Y ⊆ Xᶜ) :
    (A.cutTranspose X p q u v).HasCut Y := by
  rcases hYX with hYX | hYX
  · exact hY.cutTranspose_of_subset hA hX hf hYX
  · rw [← hasCut_transpose_iff, ← cutTranspose_compl]
    exact hY.cutTranspose_of_subset hA hX.compl hf.compl hYX

/-- CGGR Lemma 3.2(2), one block. Only the factorization at `X` and the bottom-left block of `T`
are used. -/
theorem rankOneOn_cutTranspose_symmDiff (hA : A.OffDiagNeZero)
    (hf : A.IsCutFactorization X p q u v) (hT : A.RankOneOn Tᶜ T) {k₀ l₀ m m' : n}
    (hk₀ : k₀ ∈ X) (hk₀T : k₀ ∉ T) (hl₀ : l₀ ∈ T) (hl₀X : l₀ ∈ X) (hm : m ∈ T) (hmX : m ∉ X)
    (hm' : m' ∉ T) (hm'X : m' ∉ X) :
    (A.cutTranspose X p q u v).RankOneOn (symmDiff T X) (symmDiff T X)ᶜ := by
  have hk₀' : k₀ ∈ Tᶜ := Finset.mem_compl.2 hk₀T
  have hm'' : m' ∈ Tᶜ := Finset.mem_compl.2 hm'
  have hkl : k₀ ≠ l₀ := fun h ↦ hk₀T (h ▸ hl₀)
  refine rankOneOn_of_pivot (k₀ := k₀) (l₀ := l₀) ?_ fun i hi j hj ↦ ?_
  · simp only [cutTranspose, hk₀, hl₀X, ite_true]
    exact hA k₀ l₀ hkl
  rw [Finset.mem_symmDiff] at hi
  rw [Finset.mem_compl, Finset.mem_symmDiff] at hj
  simp only [not_or, not_and, not_not] at hj
  have hjc : (j ∈ T ∧ j ∈ X) ∨ (j ∉ T ∧ j ∉ X) := by tauto
  rcases hi with ⟨hiT, hiX⟩ | ⟨hiX, hiT⟩ <;> rcases hjc with ⟨hjT, hjX⟩ | ⟨hjT, hjX⟩ <;>
    simp only [cutTranspose, hiX, hjX, hk₀, hl₀X, ite_true, ite_false]
  · -- `i ∈ T \ X`, `j ∈ T ∩ X`: compare through a vertex `m'` outside `T ∪ X`
    have e := hT m' hm'' k₀ hk₀' j hjT l₀ hl₀
    rw [hf.2 j hjX m' hm'X, hf.2 l₀ hl₀X m' hm'X] at e
    have hu : u m' ≠ 0 := by
      have := hA m' l₀ (fun h ↦ hm' (h ▸ hl₀))
      rw [hf.2 l₀ hl₀X m' hm'X] at this
      exact left_ne_zero_of_mul this
    apply mul_left_cancel₀ hu
    linear_combination q i * e
  · -- `i ∈ T \ X`, `j ∉ T ∪ X`
    have e := hT j (Finset.mem_compl.2 hjT) k₀ hk₀' i hiT l₀ hl₀
    rw [hf.2 l₀ hl₀X j hjX, hf.1 k₀ hk₀ i hiX] at e
    linear_combination e
  · -- `i ∈ X \ T`, `j ∈ T ∩ X`
    exact hT i (Finset.mem_compl.2 hiT) k₀ hk₀' j hjT l₀ hl₀
  · -- `i ∈ X \ T`, `j ∉ T ∪ X`: compare through a vertex `m ∈ T \ X`
    have e := hT i (Finset.mem_compl.2 hiT) k₀ hk₀' l₀ hl₀ m hm
    rw [hf.1 k₀ hk₀ m hmX, hf.1 i hiX m hmX] at e
    have hq : q m ≠ 0 := by
      have := hA k₀ m (fun h ↦ hk₀T (h ▸ hm))
      rw [hf.1 k₀ hk₀ m hmX] at this
      exact right_ne_zero_of_mul this
    apply mul_left_cancel₀ hq
    linear_combination (-u j) * e

/-- **CGGR Lemma 3.2(2).** If the cut `T` crosses `X` (all four regions nonempty), then
`T ∆ X` is a cut of `ct_X(A)`. -/
theorem HasCut.cutTranspose_symmDiff (hA : A.OffDiagNeZero) (hf : A.IsCutFactorization X p q u v)
    (hT : A.HasCut T) (h₁ : (X \ T).Nonempty) (h₂ : (T ∩ X).Nonempty) (h₃ : (T \ X).Nonempty)
    (h₄ : (T ∪ X)ᶜ.Nonempty) : (A.cutTranspose X p q u v).HasCut (symmDiff T X) := by
  obtain ⟨k₀, hk₀⟩ := h₁
  obtain ⟨l₀, hl₀⟩ := h₂
  obtain ⟨m, hm⟩ := h₃
  obtain ⟨m', hm'⟩ := h₄
  simp only [Finset.mem_sdiff, Finset.mem_inter, Finset.mem_compl, Finset.mem_union,
    not_or] at hk₀ hl₀ hm hm'
  rw [hasCut_iff_rankOneOn] at hT ⊢
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact Finset.one_lt_card.2 ⟨k₀, by simp [Finset.mem_symmDiff, hk₀], m,
      by simp [Finset.mem_symmDiff, hm], fun h ↦ hk₀.2 (h ▸ hm.1)⟩
  · exact Finset.one_lt_card.2 ⟨l₀, by simp [hl₀], m', by simp [hm'], fun h ↦ hm'.1 (h ▸ hl₀.1)⟩
  · exact rankOneOn_cutTranspose_symmDiff hA hf (rankOneOn_transpose.1 hT.2.2.2) hk₀.1 hk₀.2
      hl₀.1 hl₀.2 hm.1 hm.2 hm'.1 hm'.2
  · rw [← cutTranspose_transpose]
    exact rankOneOn_cutTranspose_symmDiff hA.transpose hf.transpose
      (rankOneOn_transpose.2 hT.2.2.1) hk₀.1 hk₀.2 hl₀.1 hl₀.2 hm.1 hm.2 hm'.1 hm'.2

end Lemma32

/-! ### CGGR Lemma 3.4 and minimal cuts -/

section Lemma34

variable [Fintype n] [DecidableEq n] {A B : Matrix n n 𝕂} {S X Y : Finset n} {t : n}

/-- One block of CGGR Lemma 3.4. -/
theorem rankOneOn_compl_of_insert {M : Matrix n n 𝕂} (hM : M.OffDiagNeZero) (hS : M.RankOneOn S Sᶜ)
    (ht : t ∉ S) (hXS : X ⊆ S) (hXne : X.Nonempty) (hX : M.RankOneOn X (insert t S \ X)) :
    M.RankOneOn X Xᶜ := by
  obtain ⟨k₀, hk₀⟩ := hXne
  have heq : Xᶜ = (insert t S \ X) ∪ Sᶜ := by
    ext x
    simp only [Finset.mem_compl, Finset.mem_union, Finset.mem_sdiff, Finset.mem_insert]
    constructor
    · intro hx
      by_cases hxS : x ∈ S
      · exact .inl ⟨.inr hxS, hx⟩
      · exact .inr hxS
    · rintro (⟨-, hx⟩ | hx)
      · exact hx
      · exact fun h ↦ hx (hXS h)
  rw [heq]
  have htX : t ∉ X := fun h ↦ ht (hXS h)
  exact RankOneOn.union hk₀ (by simp [htX]) (Finset.mem_compl.2 ht)
    (hM k₀ t fun h ↦ ht (h ▸ hXS hk₀)) hX (hS.mono hXS le_rfl)

/-- **CGGR Lemma 3.4.** If `S` is a cut of `A`, `t ∉ S`, and `X ⊆ S` is a cut of `A[S + t]`,
then `X` is a cut of `A`. -/
theorem hasCut_of_hasCutIn_insert (hA : A.OffDiagNeZero) (hS : A.HasCut S) (ht : t ∉ S)
    (hXS : X ⊆ S) (hX : A.HasCutIn (insert t S) X) : A.HasCut X := by
  rw [hasCut_iff_rankOneOn] at hS ⊢
  obtain ⟨-, h₁, -, h₃, h₄⟩ := hX
  have hXne : X.Nonempty := Finset.card_pos.1 (by omega)
  refine ⟨h₁, le_trans hS.2.1 (Finset.card_le_card (Finset.compl_subset_compl.2 hXS)), ?_, ?_⟩
  · exact rankOneOn_compl_of_insert hA hS.2.2.1 ht hXS hXne h₃
  · exact rankOneOn_compl_of_insert hA.transpose hS.2.2.2 ht hXS hXne h₄

/-- `S` is a cut of `A` and no proper subset of `S` is a cut. -/
def IsMinimalCut (A : Matrix n n 𝕂) (S : Finset n) : Prop :=
  A.HasCut S ∧ ∀ Y, A.HasCut Y → Y ⊆ S → Y = S

/-- A cut of minimal size is minimal. -/
theorem exists_isMinimalCut (h : ∃ X, A.HasCut X) : ∃ S, A.IsMinimalCut S := by
  classical
  obtain ⟨S, hS, hmin⟩ := (Finset.univ.filter (A.HasCut ·)).exists_min_image Finset.card
    (by obtain ⟨X, hX⟩ := h; exact ⟨X, by simpa using hX⟩)
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hS hmin
  exact ⟨S, hS, fun Y hY hYS ↦ Finset.eq_of_subset_of_card_le hYS (hmin Y hY)⟩

/-- **CGGR Lemma 3.3 (singleton case).** For a minimal cut `S` and `u ∉ S`, the principal
submatrix `A[S + u]` has no cut. -/
theorem IsMinimalCut.not_hasCutIn_insert (hA : A.OffDiagNeZero) (hS : A.IsMinimalCut S) {u : n}
    (hu : u ∉ S) (Y : Finset n) : ¬ A.HasCutIn (insert u S) Y := by
  have key : ∀ Z, A.HasCutIn (insert u S) Z → u ∉ Z → False := by
    intro Z hZ huZ
    have hZS : Z ⊆ S := fun x hx ↦
      (Finset.mem_insert.1 (hZ.1 hx)).resolve_left fun h ↦ huZ (h ▸ hx)
    have hZeq := hS.2 Z (hasCut_of_hasCutIn_insert hA hS.1 hu hZS hZ) hZS
    have h₂ := hZ.2.2.1
    rw [hZeq, Finset.insert_sdiff_of_notMem _ (Finset.notMem_mono subset_rfl hu),
      Finset.sdiff_self, Finset.card_insert_of_notMem (Finset.notMem_empty u)] at h₂
    simp at h₂
  intro hY
  by_cases huY : u ∈ Y
  · exact key _ hY.compl (by simp [huY])
  · exact key Y hY huY

/-- A cut-transpose at a cut nested with a minimal cut `S` keeps `S` minimal. -/
theorem IsMinimalCut.cutTranspose (hA : A.OffDiagNeZero) (hS : A.IsMinimalCut S) {X : Finset n}
    {p q u v : n → 𝕂} (hX : A.HasCut X) (hf : A.IsCutFactorization X p q u v)
    (hnest : S ⊆ X ∨ S ⊆ Xᶜ) : (A.cutTranspose X p q u v).IsMinimalCut S := by
  refine ⟨hS.1.cutTranspose_of_nested hA hX hf hnest, fun Y hY hYS ↦ hS.2 Y ?_ hYS⟩
  have hC := hA.cutTranspose hf
  have hf' := isCutFactorization_cutTranspose A X p q u v
  have hXC : (A.cutTranspose X p q u v).HasCut X := hf'.hasCut hX.1 hX.2.1
  have := hY.cutTranspose_of_nested hC hXC hf'
    (hnest.imp (fun h ↦ hYS.trans h) (fun h ↦ hYS.trans h))
  rwa [hf.cutTranspose_cutTranspose] at this

end Lemma34

/-! ### Cycles -/

section Cycles

variable [DecidableEq n] {A B : Matrix n n 𝕂} {U : Finset n}

/-- A diagonal similarity of principal submatrices preserves the 3-cycle products inside. -/
theorem DiagSimilar.cycle_eq (h : DiagSimilar (A.principalSubmatrix U) (B.principalSubmatrix U))
    {r i j : n} (hr : r ∈ U) (hi : i ∈ U) (hj : j ∈ U) :
    A r i * A i j * A j r = B r i * B i j * B j r := by
  obtain ⟨d, hd⟩ := diagSimilar_iff_forall_apply.1 h
  have e (x y : n) (hx : x ∈ U) (hy : y ∈ U) :
      A x y = d ⟨x, hx⟩ * B x y * ((d ⟨y, hy⟩)⁻¹ : 𝕂ˣ) := hd ⟨x, hx⟩ ⟨y, hy⟩
  rw [e r i hr hi, e i j hi hj, e j r hj hr]
  simp only [Units.val_inv_eq_inv_val]
  have := (d ⟨r, hr⟩).ne_zero
  have := (d ⟨i, hi⟩).ne_zero
  have := (d ⟨j, hj⟩).ne_zero
  field_simp

/-- A diagonal equivalence of principal submatrices fixes the 3-cycle products through `r`, up to
reversing all of them. -/
theorem DiagEquivalent.cycle_eq
    (h : DiagEquivalent (A.principalSubmatrix U) (B.principalSubmatrix U)) {r : n} (hr : r ∈ U) :
    (∀ i ∈ U, ∀ j ∈ U, A r i * A i j * A j r = B r i * B i j * B j r) ∨
      ∀ i ∈ U, ∀ j ∈ U, A r i * A i j * A j r = Bᵀ r i * Bᵀ i j * Bᵀ j r := by
  rcases h with h | h
  · exact .inl fun i hi j hj ↦ h.cycle_eq hr hi hj
  · exact .inr fun i hi j hj ↦ DiagSimilar.cycle_eq (B := Bᵀ) h hr hi hj

variable {X : Finset n} {p q u v : n → 𝕂}

/-- The 3-cycles of `ct_X(A)` through `s ∈ X` that do not use two distinct vertices of `Xᶜ` are
those of `A`. -/
theorem cycle_cutTranspose_left (hf : A.IsCutFactorization X p q u v) {s i j : n} (hs : s ∈ X)
    (hij : i ∈ X ∨ j ∈ X ∨ i = j) :
    A.cutTranspose X p q u v s i * A.cutTranspose X p q u v i j * A.cutTranspose X p q u v j s =
      A s i * A i j * A j s := by
  by_cases hi : i ∈ X <;> by_cases hj : j ∈ X <;>
    simp only [cutTranspose, hs, hi, hj, ite_true, ite_false]
  · rw [hf.1 i hi j hj, hf.2 s hs j hj]; ring
  · rw [hf.1 s hs i hi, hf.2 j hj i hi]; ring
  · obtain rfl : i = j := by tauto
    rw [hf.1 s hs i hi, hf.2 s hs i hi]; ring

/-- The 3-cycles of `ct_X(A)` through `s ∈ X` inside `Xᶜ + s` are those of `Aᵀ`. -/
theorem cycle_cutTranspose_right (hf : A.IsCutFactorization X p q u v) {s i j : n} (hs : s ∈ X)
    (hi : i = s ∨ i ∉ X) (hj : j = s ∨ j ∉ X) :
    A.cutTranspose X p q u v s i * A.cutTranspose X p q u v i j * A.cutTranspose X p q u v j s =
      Aᵀ s i * Aᵀ i j * Aᵀ j s := by
  simp only [transpose_apply]
  rcases hi with rfl | hi <;> rcases hj with rfl | hj
  · simp only [cutTranspose, hs, ite_true]
  · simp only [cutTranspose, hs, hj, ite_true, ite_false]
    rw [hf.1 i hs j hj, hf.2 i hs j hj]; ring
  · simp only [cutTranspose, hs, hi, ite_true, ite_false]
    rw [hf.1 j hs i hi, hf.2 j hs i hi]; ring
  · simp only [cutTranspose, hs, hi, hj, ite_true, ite_false]
    rw [hf.2 s hs i hi, hf.1 s hs j hj]; ring

end Cycles

end Matrix
