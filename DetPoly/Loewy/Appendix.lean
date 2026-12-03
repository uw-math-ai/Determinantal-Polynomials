/-
Copyright (c) 2026 University of Washington Math AI Lab. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import DetPoly.Loewy.BadIndex
public import DetPoly.Loewy.AppendixThm

/-!
# Loewy's Appendix: at most `n - 3` bad indices

Loewy, Theorem A.1 (with the case `n = 5` treated at the start of the Appendix): if `A` is
irreducible, has no cut, and `n ≥ 5`, then `A` has at most `n - 3` bad indices.
-/

@[expose] public section

namespace Matrix

namespace Loewy

open Finset

variable {K m : Type*} [Field K] [Fintype m] [DecidableEq m]

/-- **Loewy, Lemma 1**, row intersection, with `rank ≤ 1`: if the blocks `A[X, Xᶜ]` and
`A[Y, Yᶜ]` have rank at most one, `X ∩ Y ≠ ∅` and `Xᶜ ∩ Yᶜ ≠ ∅`, then so does
`A[X ∩ Y, (X ∩ Y)ᶜ]`, for irreducible `A`. -/
theorem rankOneOn_inter {A : Matrix m m K} (hA : A.IsIrred) {X Y : Finset m}
    (hX : A.RankOneOn X Xᶜ) (hY : A.RankOneOn Y Yᶜ) (h₁ : (X ∩ Y).Nonempty)
    (h₂ : (Xᶜ ∩ Yᶜ).Nonempty) : A.RankOneOn (X ∩ Y) (X ∩ Y)ᶜ := by
  rw [compl_inter]
  by_cases hp : ∃ s ∈ X ∩ Y, ∃ t ∈ Xᶜ ∩ Yᶜ, A s t ≠ 0
  · obtain ⟨s, hs, t, ht, hst⟩ := hp
    rw [mem_inter] at hs ht
    refine rankOneOn_of_pivot hst fun i hi j hj ↦ ?_
    rw [mem_inter] at hi
    rcases mem_union.1 hj with hj | hj
    · exact hX i hi.1 s hs.1 j hj t ht.1
    · exact hY i hi.2 s hs.2 j hj t ht.2
  push Not at hp
  by_cases hzX : ∀ s ∈ X ∩ Y, ∀ t ∈ Xᶜ, A s t = 0
  · intro i hi k hk j hj l hl
    by_cases hj' : j ∈ Xᶜ
    · rw [hzX i hi j hj', hzX k hk j hj']; ring
    by_cases hl' : l ∈ Xᶜ
    · rw [hzX i hi l hl', hzX k hk l hl']; ring
    exact hY i (mem_inter.1 hi).2 k (mem_inter.1 hk).2 j ((mem_union.1 hj).resolve_left hj') l
      ((mem_union.1 hl).resolve_left hl')
  by_cases hzY : ∀ s ∈ X ∩ Y, ∀ t ∈ Yᶜ, A s t = 0
  · intro i hi k hk j hj l hl
    by_cases hj' : j ∈ Yᶜ
    · rw [hzY i hi j hj', hzY k hk j hj']; ring
    by_cases hl' : l ∈ Yᶜ
    · rw [hzY i hi l hl', hzY k hk l hl']; ring
    exact hX i (mem_inter.1 hi).1 k (mem_inter.1 hk).1 j ((mem_union.1 hj).resolve_right hj') l
      ((mem_union.1 hl).resolve_right hl')
  exfalso
  push Not at hzX hzY
  obtain ⟨s₁, hs₁, t₁, ht₁, h₁'⟩ := hzX
  obtain ⟨s₂, hs₂, t₂, ht₂, h₂'⟩ := hzY
  rw [mem_inter] at hs₁ hs₂
  have hD : ∀ p ∈ X ∪ Y, ∀ d ∈ Xᶜ ∩ Yᶜ, A p d = 0 := by
    intro p hpXY d hd
    rw [mem_inter] at hd
    rcases mem_union.1 hpXY with hpX | hpY
    · have := hX p hpX s₁ hs₁.1 d hd.1 t₁ ht₁
      rw [hp s₁ (mem_inter.2 hs₁) d (mem_inter.2 hd), mul_zero] at this
      exact (mul_eq_zero.1 this).resolve_right h₁'
    · have := hY p hpY s₂ hs₂.2 d hd.2 t₂ ht₂
      rw [hp s₂ (mem_inter.2 hs₂) d (mem_inter.2 hd), mul_zero] at this
      exact (mul_eq_zero.1 this).resolve_right h₂'
  obtain ⟨a, ha⟩ := h₁
  obtain ⟨i, hi, j, hj, hij⟩ := hA.exists_ne_zero (X := X ∪ Y)
    ⟨a, mem_union_left _ (mem_inter.1 ha).1⟩ (by rw [compl_union]; exact h₂)
  rw [mem_union, not_or] at hj
  exact hij (hD i hi j (mem_inter.2 ⟨mem_compl.2 hj.1, mem_compl.2 hj.2⟩))

/-- **Loewy, Lemma 1**, column intersection: `A[X ∪ Y, (X ∪ Y)ᶜ]` has rank at most one. -/
theorem rankOneOn_union {A : Matrix m m K} (hA : A.IsIrred) {X Y : Finset m}
    (hX : A.RankOneOn X Xᶜ) (hY : A.RankOneOn Y Yᶜ) (h₁ : (X ∩ Y).Nonempty)
    (h₂ : (Xᶜ ∩ Yᶜ).Nonempty) : A.RankOneOn (X ∪ Y) (X ∪ Y)ᶜ := by
  rw [compl_union]
  by_cases hp : ∃ s ∈ X ∩ Y, ∃ t ∈ Xᶜ ∩ Yᶜ, A s t ≠ 0
  · obtain ⟨s, hs, t, ht, hst⟩ := hp
    rw [mem_inter] at hs ht
    refine rankOneOn_of_pivot hst fun i hi j hj ↦ ?_
    rw [mem_inter] at hj
    rcases mem_union.1 hi with hi | hi
    · exact hX i hi s hs.1 j hj.1 t ht.1
    · exact hY i hi s hs.2 j hj.2 t ht.2
  push Not at hp
  by_cases hzX : ∀ p ∈ X, ∀ d ∈ Xᶜ ∩ Yᶜ, A p d = 0
  · intro i hi k hk j hj l hl
    by_cases hi' : i ∈ X
    · rw [hzX i hi' j hj, hzX i hi' l hl]; ring
    by_cases hk' : k ∈ X
    · rw [hzX k hk' j hj, hzX k hk' l hl]; ring
    exact hY i ((mem_union.1 hi).resolve_left hi') k ((mem_union.1 hk).resolve_left hk') j
      (mem_inter.1 hj).2 l (mem_inter.1 hl).2
  by_cases hzY : ∀ p ∈ Y, ∀ d ∈ Xᶜ ∩ Yᶜ, A p d = 0
  · intro i hi k hk j hj l hl
    by_cases hi' : i ∈ Y
    · rw [hzY i hi' j hj, hzY i hi' l hl]; ring
    by_cases hk' : k ∈ Y
    · rw [hzY k hk' j hj, hzY k hk' l hl]; ring
    exact hX i ((mem_union.1 hi).resolve_right hi') k ((mem_union.1 hk).resolve_right hk') j
      (mem_inter.1 hj).1 l (mem_inter.1 hl).1
  exfalso
  push Not at hzX hzY
  obtain ⟨p₁, hp₁, d₁, hd₁, h₁'⟩ := hzX
  obtain ⟨p₂, hp₂, d₂, hd₂, h₂'⟩ := hzY
  rw [mem_inter] at hd₁ hd₂
  have hZ : ∀ s ∈ X ∩ Y, ∀ j ∈ Xᶜ ∪ Yᶜ, A s j = 0 := by
    intro s hs j hj
    rw [mem_inter] at hs
    rcases mem_union.1 hj with hj | hj
    · have := hX s hs.1 p₁ hp₁ j hj d₁ hd₁.1
      rw [hp s (mem_inter.2 hs) d₁ (mem_inter.2 hd₁), zero_mul] at this
      exact (mul_eq_zero.1 this).resolve_right h₁'
    · have := hY s hs.2 p₂ hp₂ j hj d₂ hd₂.2
      rw [hp s (mem_inter.2 hs) d₂ (mem_inter.2 hd₂), zero_mul] at this
      exact (mul_eq_zero.1 this).resolve_right h₂'
  obtain ⟨d, hd⟩ := h₂
  obtain ⟨i, hi, j, hj, hij⟩ := hA.exists_ne_zero (X := X ∩ Y) h₁
    ⟨d, by rw [compl_inter]; exact mem_union_left _ (mem_inter.1 hd).1⟩
  exact hij (hZ i hi j (by rw [← compl_inter]; exact mem_compl.2 hj))

/-- The family of rank-one forward blocks of an irreducible matrix without cuts is a Loewy
family. -/
theorem isLoewyFamily_rankOneOn {A : Matrix m m K} (hA : A.IsIrred) (hX : ∀ X, ¬ A.HasCut X) :
    IsLoewyFamily fun X ↦ A.RankOneOn X Xᶜ where
  inter h₁ h₂ h₃ h₄ := rankOneOn_inter hA h₁ h₂ h₃ h₄
  union h₁ h₂ h₃ h₄ := rankOneOn_union hA h₁ h₂ h₃ h₄
  nocut {X} h₁ h₂ := by
    by_contra! hc
    apply hX X
    rw [hasCut_iff_rankOneOn, rankOneOn_transpose]
    rw [compl_compl] at h₂
    exact ⟨hc.1, hc.2, h₁, h₂⟩

/-- A bad index of the matrix is a bad index of its family. -/
theorem isBad_imp {A : Matrix m m K} {i : m} (h : IsBad A i) :
    Bad1 (fun X ↦ A.RankOneOn X Xᶜ) i ∨ Bad2 (fun X ↦ A.RankOneOn X Xᶜ) i := by
  obtain ⟨α, β, hd, hu, h₁, h₂, h⟩ := h
  have hp : Part i α β := ⟨hd, hu, h₁, h₂⟩
  simp only [rank_finsetSubmatrix_le_one_iff] at h
  rcases h with ⟨h₃, h₄⟩ | ⟨h₃, h₄⟩
  · refine .inl ⟨α, β, hp, ?_, ?_⟩
    · change A.RankOneOn (insert i α) (insert i α)ᶜ
      rwa [hp.compl_insert_left]
    · change A.RankOneOn (insert i β) (insert i β)ᶜ
      rwa [hp.compl_insert_right]
  · have hαc : αᶜ = insert i β := by rw [← hp.compl_insert_right, compl_compl]
    have hβc : βᶜ = insert i α := by rw [← hp.compl_insert_left, compl_compl]
    refine .inr ⟨α, β, hp, ?_, ?_⟩
    · change A.RankOneOn α αᶜ
      rwa [hαc]
    · change A.RankOneOn β βᶜ
      rwa [hβc]

open Classical in
/-- **Loewy, Theorem A.1.** An irreducible matrix of size `n ≥ 5` without cuts has at most
`n - 3` bad indices. -/
theorem card_isBad_le {A : Matrix m m K} (hA : A.IsIrred) (hX : ∀ X, ¬ A.HasCut X)
    (hn : 5 ≤ Fintype.card m) :
    (univ.filter fun i ↦ IsBad A i).card ≤ Fintype.card m - 3 := by
  refine le_trans (card_le_card fun i hi ↦ ?_)
    (card_bad_le_family (isLoewyFamily_rankOneOn hA hX) hn)
  simp only [mem_filter, mem_univ, true_and] at hi ⊢
  exact isBad_imp hi

end Loewy

end Matrix
