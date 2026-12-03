/-
Copyright (c) 2026 University of Washington Math AI Lab. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import DetPoly.CGGR.NonzeroEntries

/-!
# Invariance of cut-transposes

How cut-transposing interacts with diagonal similarity, irreducibility and diagonal shifts. These
are the facts that let a cut sequence be moved between matrices (CGGR Lemma 2.15, Claim 3.8, and
the descent from a field extension).

* `DiagSimilar.hasCut_iff`, `DiagSimilar.isIrred_iff`: diagonal similarity preserves cuts and
  irreducibility.
* `DiagSimilar.cutTranspose`: if `A' ~DS A` and `A` is irreducible, then cut-transposing both at
  a common cut, with *any* factorizations, gives diagonally similar matrices. With `A' = A` this
  is CGGR Remark 2.11 (`cutTranspose_diagSimilar_cutTranspose`).
* `IsIrred.cutTranspose`: a cut-transpose of an irreducible matrix is irreducible. Hence so is
  every matrix along a cut sequence (`CutSeq.isIrred`).
* `cutTranspose_add_diagonal`: `ct_X(A + D) = ct_X(A) + D` for diagonal `D`.

## Irreducibility of `ct_X(A)`

If nothing enters `S` in `ct_X(A)`, then, depending on which factors vanish on which part of `S`,
nothing enters one of `Xᶜ \ S`, `S`, `X ∩ S` or `Sᶜ` in `A`.
-/

@[expose] public section

namespace Matrix

variable {R 𝕂 n : Type*} [Fintype n] [DecidableEq n]

section CommRing

variable [CommRing R]

omit [Fintype n] in
/-- Cut-transposing commutes with adding a diagonal matrix. -/
theorem cutTranspose_add_diagonal (A : Matrix n n R) (X : Finset n) (p q u v d : n → R) :
    (A + diagonal d).cutTranspose X p q u v = A.cutTranspose X p q u v + diagonal d := by
  ext i j
  by_cases hi : i ∈ X <;> by_cases hj : j ∈ X <;> rcases eq_or_ne i j with rfl | hij <;>
    simp_all [cutTranspose, diagonal_apply_ne, Ne.symm]

omit [Fintype n] in
/-- Adding a diagonal matrix does not change the factorizations of the cross blocks. -/
theorem isCutFactorization_add_diagonal_iff {A : Matrix n n R} {X : Finset n} {p q u v : n → R}
    (d : n → R) :
    (A + diagonal d).IsCutFactorization X p q u v ↔ A.IsCutFactorization X p q u v := by
  have h (i j : n) (hi : i ∈ X) (hj : j ∉ X) :
      (A + diagonal d) i j = A i j ∧ (A + diagonal d) j i = A j i := by
    have hij : i ≠ j := by rintro rfl; exact hj hi
    simp [diagonal_apply_ne _ hij, diagonal_apply_ne _ hij.symm]
  unfold IsCutFactorization
  constructor
  · rintro ⟨h₁, h₂⟩
    exact ⟨fun i hi j hj ↦ (h i j hi hj).1 ▸ h₁ i hi j hj,
      fun i hi j hj ↦ (h i j hi hj).2 ▸ h₂ i hi j hj⟩
  · rintro ⟨h₁, h₂⟩
    exact ⟨fun i hi j hj ↦ (h i j hi hj).1.symm ▸ h₁ i hi j hj,
      fun i hi j hj ↦ (h i j hi hj).2.symm ▸ h₂ i hi j hj⟩

end CommRing

variable [Field 𝕂] {A A' B : Matrix n n 𝕂} {X : Finset n} {p q u v p' q' u' v' : n → 𝕂}

/-- Diagonal similarity preserves irreducibility: both matrices have the same zero pattern. -/
theorem DiagSimilar.isIrred_iff (h : DiagSimilar A B) : A.IsIrred ↔ B.IsIrred := by
  obtain ⟨d, hd⟩ := diagSimilar_iff_forall_apply.1 h
  have hz (i j : n) : A i j = 0 ↔ B i j = 0 := by simp [hd]
  have h₁ := isReducible_iff_exists_set (A := A)
  have h₂ := isReducible_iff_exists_set (A := B)
  simp only [hz] at h₁
  unfold IsReducible at h₁ h₂
  rw [← not_iff_not, h₁, h₂]

/-- Diagonal similarity preserves cuts. -/
theorem DiagSimilar.hasCut_iff (h : DiagSimilar A B) : A.HasCut X ↔ B.HasCut X := by
  obtain ⟨d, hd⟩ := diagSimilar_iff_forall_apply.1 h
  have key (i j k l : n) :
      A i j * A k l = A i l * A k j ↔ B i j * B k l = B i l * B k j := by
    have hc : (d i : 𝕂) * d k * ((↑(d j)⁻¹ : 𝕂) * ↑(d l)⁻¹) ≠ 0 := by simp
    rw [hd, hd, hd, hd]
    constructor <;> intro h
    · apply mul_left_cancel₀ hc
      linear_combination h
    · linear_combination (d i * d k * ((↑(d j)⁻¹ : 𝕂) * ↑(d l)⁻¹) : 𝕂) * h
  simp only [hasCut_iff_cross, key]

omit [Fintype n] [DecidableEq n] in
/-- Two factorizations of a nonzero rank-one block agree up to a scalar: if
`p' i q' j = a i p i (q j b j)` on `s × t` and `p q` does not vanish there, then `p' = α a p` on
`s` and `q' α = q b` on `t`. -/
theorem exists_scale_of_mul_eq {s t : n → Prop} {p q p' q' a b : n → 𝕂}
    (h : ∀ i, s i → ∀ j, t j → p' i * q' j = a i * p i * (q j * b j))
    (h0 : ∃ i, s i ∧ ∃ j, t j ∧ p i * q j ≠ 0) (ha : ∀ i, a i ≠ 0) (hb : ∀ j, b j ≠ 0) :
    ∃ α : 𝕂, α ≠ 0 ∧ (∀ i, s i → p' i = α * a i * p i) ∧ ∀ j, t j → q' j * α = q j * b j := by
  obtain ⟨i₀, hi₀, j₀, hj₀, h₀⟩ := h0
  have hp₀ : p i₀ ≠ 0 := left_ne_zero_of_mul h₀
  have hq₀ : q j₀ ≠ 0 := right_ne_zero_of_mul h₀
  have h₀' : p' i₀ * q' j₀ ≠ 0 := by
    rw [h i₀ hi₀ j₀ hj₀]
    exact mul_ne_zero (mul_ne_zero (ha i₀) hp₀) (mul_ne_zero hq₀ (hb j₀))
  have hp₀' : p' i₀ ≠ 0 := left_ne_zero_of_mul h₀'
  refine ⟨p' i₀ / (a i₀ * p i₀), div_ne_zero hp₀' (mul_ne_zero (ha i₀) hp₀),
    fun i hi ↦ ?_, fun j hj ↦ ?_⟩
  · have hc : q j₀ * b j₀ ≠ 0 := mul_ne_zero hq₀ (hb j₀)
    field_simp [ha i₀]
    apply mul_left_cancel₀ hc
    linear_combination (a i₀ * p i₀) * h i hi j₀ hj₀ - p' i * h i₀ hi₀ j₀ hj₀ +
      p' i₀ * h i hi j₀ hj₀ - (a i₀ * p i₀) * h i hi j₀ hj₀
  · field_simp [ha i₀]
    linear_combination h i₀ hi₀ j hj

/-- **Cut-transposes respect diagonal similarity** (with CGGR Remark 2.11 as the case
`A' = A`). If `A' ~DS A` and `A` is irreducible, then cut-transposing both at a common cut `X`,
with any factorizations, gives diagonally similar matrices.

Writing `A' = D A D⁻¹`, the factors satisfy `p' = α D p`, `q' = α⁻¹ D⁻¹ q`, `u' = β D u`,
`v' = β⁻¹ D⁻¹ v`; then `ct_X(A') = E ct_X(A) E⁻¹` with `E = D` on `X` and `E = (αβ D)⁻¹` on
`Xᶜ`. -/
theorem DiagSimilar.cutTranspose (hd : DiagSimilar A' A) (hA : A.IsIrred) (hX : X.Nonempty)
    (hXc : Xᶜ.Nonempty) (hf' : A'.IsCutFactorization X p' q' u' v')
    (hf : A.IsCutFactorization X p q u v) :
    DiagSimilar (A'.cutTranspose X p' q' u' v') (A.cutTranspose X p q u v) := by
  rw [diagSimilar_iff_forall_apply] at hd ⊢
  obtain ⟨d, hd⟩ := hd
  simp only [Units.val_inv_eq_inv_val] at hd
  have hd0 (i : n) : (d i : 𝕂) ≠ 0 := (d i).ne_zero
  have hdi0 (i : n) : (d i : 𝕂)⁻¹ ≠ 0 := inv_ne_zero (hd0 i)
  -- the two cross blocks of `A` are nonzero
  obtain ⟨i₀, hi₀, j₀, hj₀, h₀⟩ := hA.exists_ne_zero hX hXc
  obtain ⟨j₁, hj₁, i₁, hi₁, h₁⟩ := hA.exists_ne_zero hXc (by rwa [compl_compl])
  rw [Finset.mem_compl] at hj₁
  rw [Finset.mem_compl, not_not] at hi₁
  rw [hf.1 i₀ hi₀ j₀ hj₀] at h₀
  rw [hf.2 i₁ hi₁ j₁ hj₁] at h₁
  obtain ⟨α, hα, hp, hq⟩ := exists_scale_of_mul_eq (s := (· ∈ X)) (t := (· ∉ X)) (p := p) (q := q)
    (p' := p') (q' := q') (a := fun i ↦ (d i : 𝕂)) (b := fun i ↦ (d i : 𝕂)⁻¹)
    (fun i hi j hj ↦ by rw [← hf'.1 i hi j hj, hd, hf.1 i hi j hj]; ring)
    ⟨i₀, hi₀, j₀, hj₀, h₀⟩ hd0 hdi0
  obtain ⟨β, hβ, hu, hv⟩ := exists_scale_of_mul_eq (s := (· ∉ X)) (t := (· ∈ X)) (p := u) (q := v)
    (p' := u') (q' := v') (a := fun i ↦ (d i : 𝕂)) (b := fun i ↦ (d i : 𝕂)⁻¹)
    (fun j hj i hi ↦ by rw [← hf'.2 i hi j hj, hd, hf.2 i hi j hj]; ring)
    ⟨j₁, hj₁, i₁, hi₁, h₁⟩ hd0 hdi0
  have hαβ : α * β ≠ 0 := mul_ne_zero hα hβ
  refine ⟨fun i ↦ if i ∈ X then d i else (d i * Units.mk0 (α * β) hαβ)⁻¹, fun i j ↦ ?_⟩
  by_cases hi : i ∈ X <;> by_cases hj : j ∈ X <;>
    simp only [Matrix.cutTranspose, hi, hj, ite_true, ite_false, Units.val_inv_eq_inv_val,
      Units.val_mul, Units.val_mk0, inv_inv]
  · rw [hd]
  · rw [hp i hi, hu j hj]
    ring
  · rw [eq_div_of_mul_eq hα (hq i hi), eq_div_of_mul_eq hβ (hv j hj)]
    field_simp
  · rw [hd]
    field_simp

/-- **CGGR Remark 2.11.** For a cut of an irreducible matrix, any two factorizations of the cross
blocks give diagonally similar cut-transposes. -/
theorem cutTranspose_diagSimilar_cutTranspose (hA : A.IsIrred) (hX : X.Nonempty)
    (hXc : Xᶜ.Nonempty) (hf' : A.IsCutFactorization X p' q' u' v')
    (hf : A.IsCutFactorization X p q u v) :
    DiagSimilar (A.cutTranspose X p' q' u' v') (A.cutTranspose X p q u v) :=
  (DiagSimilar.refl A).cutTranspose hA hX hXc hf' hf

/-- A cut-transpose of an irreducible matrix is irreducible. -/
theorem IsIrred.cutTranspose (hA : A.IsIrred) (hX : X.Nonempty) (hXc : Xᶜ.Nonempty)
    (hf : A.IsCutFactorization X p q u v) : (A.cutTranspose X p q u v).IsIrred := by
  by_contra hred
  obtain ⟨S, ⟨s, hs⟩, ⟨t, ht⟩, hS⟩ := isReducible_iff_exists_set.1 hred
  -- nothing enters `S` in `ct_X(A)`, block by block
  have ha : ∀ i ∈ X, i ∉ S → ∀ j ∈ X, j ∈ S → A i j = 0 := fun i hi hiS j hj hjS ↦ by
    simpa [Matrix.cutTranspose, hi, hj] using hS i hiS j hjS
  have hb : ∀ i ∉ X, i ∉ S → ∀ j ∉ X, j ∈ S → A j i = 0 := fun i hi hiS j hj hjS ↦ by
    simpa [Matrix.cutTranspose, hi, hj] using hS i hiS j hjS
  have hc : ∀ i ∈ X, i ∉ S → ∀ j ∉ X, j ∈ S → p i * u j = 0 := fun i hi hiS j hj hjS ↦ by
    simpa [Matrix.cutTranspose, hi, hj] using hS i hiS j hjS
  have hd : ∀ i ∉ X, i ∉ S → ∀ j ∈ X, j ∈ S → q i * v j = 0 := fun i hi hiS j hj hjS ↦ by
    simpa [Matrix.cutTranspose, hi, hj] using hS i hiS j hjS
  -- the cross blocks of `A` are nonzero
  obtain ⟨i₀, hi₀, j₀, hj₀, h₀⟩ := hA.exists_ne_zero hX hXc
  obtain ⟨j₁, hj₁, i₁, hi₁, h₁⟩ := hA.exists_ne_zero hXc (by rwa [compl_compl])
  rw [Finset.mem_compl] at hj₁
  rw [Finset.mem_compl, not_not] at hi₁
  rw [hf.1 i₀ hi₀ j₀ hj₀] at h₀
  rw [hf.2 i₁ hi₁ j₁ hj₁] at h₁
  by_cases hq : ∀ i ∉ X, i ∉ S → q i = 0
  · by_cases hT : ∃ k, k ∉ X ∧ k ∉ S
    · -- nothing enters `Xᶜ \ S` in `A`
      refine isReducible_iff_exists_set.2
        ⟨{k | k ∉ X ∧ k ∉ S}, hT, ?_, fun i hi j hj ↦ ?_⟩ hA
      · obtain ⟨x, hx⟩ := hX
        exact ⟨x, by simp [hx]⟩
      · simp only [Set.mem_ofPred_eq, not_and_or, not_not] at hi hj
        by_cases hiX : i ∈ X
        · rw [hf.1 i hiX j hj.1, hq j hj.1 hj.2, mul_zero]
        · exact hb j hj.1 hj.2 i hiX (hi.resolve_left hiX)
    · -- `Xᶜ ⊆ S`, and nothing enters `S` in `A`
      simp only [not_exists, not_and, not_not] at hT
      have hp : ∀ i ∈ X, i ∉ S → p i = 0 := fun i hi hiS ↦
        (mul_eq_zero.1 (hc i hi hiS j₁ hj₁ (hT j₁ hj₁))).resolve_right
          (left_ne_zero_of_mul h₁)
      refine isReducible_iff_exists_set.2 ⟨S, ⟨s, hs⟩, ⟨t, ht⟩, fun i hi j hj ↦ ?_⟩ hA
      have hiX : i ∈ X := by
        by_contra h
        exact hi (hT i h)
      by_cases hjX : j ∈ X
      · exact ha i hiX hi j hjX hj
      · rw [hf.1 i hiX j hjX, hp i hiX hi, zero_mul]
  · have hv : ∀ j ∈ X, j ∈ S → v j = 0 := by
      simp only [not_forall] at hq
      obtain ⟨i, hi, hiS, hqi⟩ := hq
      exact fun j hj hjS ↦ (mul_eq_zero.1 (hd i hi hiS j hj hjS)).resolve_left hqi
    by_cases hT : ∃ k, k ∈ X ∧ k ∈ S
    · -- nothing enters `X ∩ S` in `A`
      refine isReducible_iff_exists_set.2
        ⟨{k | k ∈ X ∧ k ∈ S}, hT, ?_, fun i hi j hj ↦ ?_⟩ hA
      · obtain ⟨x, hx⟩ := hXc
        exact ⟨x, by simp_all⟩
      · simp only [Set.mem_ofPred_eq, not_and_or] at hi hj
        by_cases hiX : i ∈ X
        · exact ha i hiX (hi.resolve_left (not_not.2 hiX)) j hj.1 hj.2
        · rw [hf.2 j hj.1 i hiX, hv j hj.1 hj.2, mul_zero]
    · -- `S ⊆ Xᶜ`, and nothing leaves `S` in `A`
      simp only [not_exists, not_and] at hT
      have hu : ∀ j ∉ X, j ∈ S → u j = 0 := fun j hj hjS ↦
        (mul_eq_zero.1 (hc i₀ hi₀ (hT i₀ hi₀) j hj hjS)).resolve_left (left_ne_zero_of_mul h₀)
      refine isReducible_iff_exists_set.2 ⟨Sᶜ, ⟨t, ht⟩, ⟨s, by simpa using hs⟩, fun i hi j hj ↦ ?_⟩
        hA
      simp only [Set.mem_compl_iff, not_not] at hi hj
      have hiX : i ∉ X := fun h ↦ hT i h hi
      by_cases hjX : j ∈ X
      · rw [hf.2 j hjX i hiX, hu i hiX hi, zero_mul]
      · exact hb j hjX hj i hiX hi

theorem HasCut.nonempty (h : A.HasCut X) : X.Nonempty :=
  Finset.card_pos.1 (by have := h.1; omega)

theorem HasCut.compl_nonempty (h : A.HasCut X) : Xᶜ.Nonempty :=
  Finset.card_pos.1 (by have := h.2.1; omega)

/-- A cut gives a factorization of the cross blocks. -/
theorem HasCut.exists_isCutFactorization (h : A.HasCut X) :
    ∃ p q u v : n → 𝕂, A.IsCutFactorization X p q u v := by
  obtain ⟨p, q, u, v, h₁, h₂⟩ := h.exists_factors
  exact ⟨p, q, u, v, h₁, h₂⟩

theorem IsCutTransposeAt.isIrred (h : A.IsCutTransposeAt X B) (hA : A.IsIrred) : B.IsIrred := by
  obtain ⟨hX, p, q, u, v, hf, rfl⟩ := h
  exact hA.cutTranspose hX.nonempty hX.compl_nonempty hf

/-- Every matrix along a cut sequence from an irreducible matrix is irreducible. -/
theorem CutSeq.isIrred {Xs : List (Finset n)} (h : CutSeq A Xs B) (hA : A.IsIrred) :
    B.IsIrred := by
  induction h with
  | nil => exact hA
  | cons hstep _ ih => exact ih (hstep.isIrred hA)

end Matrix
