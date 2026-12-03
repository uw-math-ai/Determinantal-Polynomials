/-
Copyright (c) 2026 University of Washington Math AI Lab. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import DetPoly.Loewy.AppendixA1

/-!
# Loewy's Appendix, Lemmas A.6–A.8: pairs of type-1 bad indices

Witnesses `(α, β)` with `β` minimal (Loewy's definition before Lemma A.7) and the stability of two
bad indices. We state stability symmetrically: the side of `i` not containing `j` and the side of
`j` not containing `i` are disjoint; this is equivalent to Loewy's definition.
-/

@[expose] public section

namespace Matrix

namespace Loewy

open Finset

variable {m : Type*} [Fintype m] [DecidableEq m] {F : Finset m → Prop}

/-- **Lemma A.6.** For `i, j ∈ 𝓑₁` with `j ∈ αi` and `i ∈ αj`: (i) `αi \ {j}` meets `βj`;
(ii) `αj \ {i}` meets `βi`; (iii) if `αi \ {j}` meets `αj \ {i}`, then `|βi ∩ βj| ≤ 1`. -/
theorem A6_i (hF : IsLoewyFamily F) {i j : m} {αi βi αj βj : Finset m}
    (hi : Bad1W F i αi βi) (hj : Bad1W F j αj βj) (hji : j ∈ αi) (hij : i ∈ αj) :
    ∃ x ∈ αi, x ≠ j ∧ x ∈ βj := by
  by_contra! h
  obtain ⟨hpi, hLi, hRi⟩ := hi
  obtain ⟨hpj, hLj, hRj⟩ := hj
  have hβ : βj ⊆ βi := by
    intro w hw
    have hwi : w ≠ i := fun e ↦ hpj.not_both (e ▸ hij) hw
    have hwj : w ≠ j := fun e ↦ hpj.notMem_right (e ▸ hw)
    refine (hpi.mem_or hwi).resolve_left fun hα ↦ h w hα hwj hw
  obtain ⟨a, ha⟩ := card_pos.1 (by have := hpj.2.2.2; omega : 0 < βj.card)
  obtain ⟨b, hb, hbj⟩ : ∃ b ∈ αi, b ≠ j := by
    by_contra! hc
    have : αi.card ≤ 1 := card_le_one.2 fun a ha b hb ↦ (hc a ha).trans (hc b hb).symm
    have := hpi.2.2.1
    omega
  have hbi : b ≠ i := fun e ↦ hpi.notMem_left (e ▸ hb)
  have hai : a ≠ i := fun e ↦ hpj.not_both (e ▸ hij) ha
  have haj : a ≠ j := fun e ↦ hpj.notMem_right (e ▸ ha)
  have hR := hF.ri hRi hRj (a := a) (b := b) (mem_insert_of_mem (hβ ha)) (mem_insert_of_mem ha)
    (by simp only [mem_insert, not_or]; exact ⟨hbi, fun h' ↦ hpi.not_both hb h'⟩)
    (by simp only [mem_insert, not_or]; exact ⟨hbj, h b hb hbj⟩)
  have hL := hF.ci hLi hLj (a := i) (b := a) (mem_insert_self _ _) (mem_insert_of_mem hij)
    (by simp only [mem_insert, not_or]; exact ⟨hai, fun h' ↦ hpi.not_both h' (hβ ha)⟩)
    (by simp only [mem_insert, not_or]; exact ⟨haj, fun h' ↦ hpj.not_both h' ha⟩)
  refine hF.false_of_compl hR hL (fun w ↦ ?_) ?_
    (two_le_card_of_mem (a := i) (b := j) (by simp) (by simp) (fun e ↦ hpi.notMem_left (e ▸ hji)))
  · have := h w
    simp only [mem_insert, mem_inter, mem_union, hpi.iff_left, hpj.iff_left] at this hji hij ⊢
    grind
  · exact le_trans hpj.2.2.2 (card_le_card fun w hw ↦ mem_inter.2
      ⟨mem_insert_of_mem (hβ hw), mem_insert_of_mem hw⟩)

theorem A6_iii (hF : IsLoewyFamily F) {i j : m} {αi βi αj βj : Finset m}
    (hi : Bad1W F i αi βi) (hj : Bad1W F j αj βj) (hji : j ∈ αi) (hij : i ∈ αj)
    (h : ∃ x ∈ αi, x ∈ αj ∧ x ≠ i ∧ x ≠ j) : (βi ∩ βj).card ≤ 1 := by
  by_contra! hc
  obtain ⟨x, hxi, hxj, hxi', hxj'⟩ := h
  obtain ⟨hpi, hLi, hRi⟩ := hi
  obtain ⟨hpj, hLj, hRj⟩ := hj
  obtain ⟨a, ha⟩ := card_pos.1 (by omega : 0 < (βi ∩ βj).card)
  rw [mem_inter] at ha
  have hai : a ≠ i := fun e ↦ hpi.notMem_right (e ▸ ha.1)
  have haj : a ≠ j := fun e ↦ hpj.notMem_right (e ▸ ha.2)
  have hR := hF.ri hRi hRj (a := a) (b := x) (mem_insert_of_mem ha.1) (mem_insert_of_mem ha.2)
    (by simp only [mem_insert, not_or]; exact ⟨hxi', fun h' ↦ hpi.not_both hxi h'⟩)
    (by simp only [mem_insert, not_or]; exact ⟨hxj', fun h' ↦ hpj.not_both hxj h'⟩)
  have hL := hF.ci hLi hLj (a := i) (b := a) (mem_insert_self _ _) (mem_insert_of_mem hij)
    (by simp only [mem_insert, not_or]; exact ⟨hai, fun h' ↦ hpi.not_both h' ha.1⟩)
    (by simp only [mem_insert, not_or]; exact ⟨haj, fun h' ↦ hpj.not_both h' ha.2⟩)
  refine hF.false_of_compl hR hL (fun w ↦ ?_) ?_
    (two_le_card_of_mem (a := i) (b := j) (by simp) (by simp) (fun e ↦ hpi.notMem_left (e ▸ hji)))
  · simp only [mem_insert, mem_inter, mem_union, hpi.iff_left, hpj.iff_left] at hji hij ⊢
    grind
  · exact le_trans hc (card_le_card fun w hw ↦ mem_inter.2
      ⟨mem_insert_of_mem (mem_inter.1 hw).1, mem_insert_of_mem (mem_inter.1 hw).2⟩)

/-! ### Minimal witnesses -/

/-- `β` is minimal for `i` (Loewy, definition before Lemma A.7): every side of every type-1
witness of `i` has at least `|β|` elements. -/
def MinW (F : Finset m → Prop) (i : m) (α β : Finset m) : Prop :=
  Bad1W F i α β ∧ ∀ γ δ, Bad1W F i γ δ → β.card ≤ γ.card

theorem MinW.card_le {i : m} {α β : Finset m} (h : MinW F i α β) : β.card ≤ α.card :=
  h.2 α β h.1

theorem exists_minW {i : m} (h : Bad1 F i) : ∃ α β, MinW F i α β := by
  classical
  obtain ⟨α₀, β₀, h₀⟩ := h
  set W := (univ : Finset (Finset m × Finset m)).filter fun p ↦ Bad1W F i p.1 p.2
  obtain ⟨p, hp, hmin⟩ := W.exists_min_image (fun p ↦ p.1.card)
    ⟨(α₀, β₀), by simp [W, h₀]⟩
  simp only [W, mem_filter, mem_univ, true_and] at hp
  refine ⟨p.2, p.1, hp.symm, fun γ δ hγ ↦ ?_⟩
  exact hmin (γ, δ) (by simp [W, hγ])

/-- From Lemma A.1(i): a side of a type-1 witness containing an index of `𝓑₁` has at least three
elements. -/
theorem three_le_of_mem (hF : IsLoewyFamily F) {i j : m} {γ δ : Finset m}
    (hj : Bad1W F j γ δ) (hi : i ∈ γ) (hbi : Bad1 F i) : 3 ≤ γ.card := by
  by_contra! hc
  obtain ⟨p, q, hpq, hγ⟩ := card_eq_two.1 (le_antisymm (by omega) hj.1.2.2.1)
  rw [hγ] at hi hj
  rcases mem_insert.1 hi with rfl | hi
  · exact A1_i hF hpq hj.symm hbi
  · rw [mem_singleton] at hi
    subst hi
    exact A1_i hF hpq.symm (by rw [pair_comm]; exact hj.symm) hbi

/-- A type-1 witness of `j` from two members of the family that meet exactly in `j` and cover
`N`. -/
theorem bad1W_of_cover {j : m} {X₁ X₂ : Finset m} (hX₁ : F X₁) (hX₂ : F X₂) (hj₁ : j ∈ X₁)
    (hj₂ : j ∈ X₂) (hcov : ∀ x, x ≠ j → (x ∈ X₁ ↔ x ∉ X₂)) (h₁ : 2 ≤ (X₁.erase j).card)
    (h₂ : 2 ≤ (X₂.erase j).card) : Bad1W F j (X₁.erase j) (X₂.erase j) := by
  refine ⟨⟨?_, ?_, h₁, h₂⟩, by rwa [insert_erase hj₁], by rwa [insert_erase hj₂]⟩
  · rw [disjoint_left]
    intro x hx₁ hx₂
    rw [mem_erase] at hx₁ hx₂
    exact (hcov x hx₁.1).1 hx₁.2 hx₂.2
  · ext x
    simp only [mem_union, mem_erase, mem_compl, mem_singleton]
    constructor
    · rintro (h | h) <;> exact h.1
    · intro hx
      by_cases h : x ∈ X₁
      · exact .inl ⟨hx, h⟩
      · exact .inr ⟨hx, by_contra fun h' ↦ h ((hcov x hx).2 h')⟩

omit [Fintype m] in
theorem card_le_add_of_subset_union {s t u : Finset m} (h : s ⊆ t ∪ u) :
    s.card ≤ t.card + u.card :=
  (card_le_card h).trans (card_union_le _ _)

/-- **Lemma A.7.** If `βi`, `βj` are minimal and `|βi| ≤ |βj|`, then `j ∈ αi`. Loewy's case
analysis, with the minimality step shortened: the new witness of `j` has a side inside
`βi \ {j}`, which is smaller than `βj`. -/
theorem A7 (hF : IsLoewyFamily F) {i j : m} {αi βi αj βj : Finset m} (hi : MinW F i αi βi)
    (hj : MinW F j αj βj) (hij : i ≠ j) (hle : βi.card ≤ βj.card) : j ∈ αi := by
  by_contra hjα
  have hi1 := hi.1
  have hj1 := hj.1
  have hjβ : j ∈ βi := (hi1.1.mem_or hij.symm).resolve_left hjα
  have h3 : 3 ≤ βi.card := three_le_of_mem hF hi1.symm hjβ ⟨_, _, hj1⟩
  have hβie : (βi.erase j).card + 1 = βi.card := card_erase_add_one hjβ
  have hαi := hi1.1.iff_left
  have hαj := hj1.1.iff_left
  have hiβi := hi1.1.notMem_right
  have hjβj := hj1.1.notMem_right
  rcases hj1.1.mem_or hij with hiα | hiβ
  · -- Case 1: `i ∈ αj`
    obtain ⟨x₁, hx₁β, hx₁j, hx₁βj⟩ := A6_i hF hi1.symm hj1 hjβ hiα
    obtain ⟨x₂, hx₂α, hx₂i, hx₂αi⟩ := A6_i hF hj1 hi1.symm hiα hjβ
    have h3' := A6_iii hF hi1.symm hj1 hjβ hiα
    have hcl : ((βi.erase j) ∩ βj).card ≤ 1 := by
      by_contra! hc
      obtain ⟨c, hc'⟩ := card_pos.1 (by omega : 0 < ((βi.erase j) ∩ βj).card)
      simp only [mem_inter, mem_erase] at hc'
      have X₁ := hF.ci hi1.2.1 hj1.2.1 (a := i) (b := c) (mem_insert_self _ _)
        (mem_insert_of_mem hiα) (by rw [mem_insert, hαi]; grind) (by rw [mem_insert, hαj]; grind)
      have X₂ := hF.ri hi1.2.2 hj1.2.2 (a := j) (b := x₂) (mem_insert_of_mem hjβ)
        (mem_insert_self _ _) (by rw [mem_insert]; rw [hαi] at hx₂αi; grind)
        (by rw [mem_insert]; rw [hαj] at hx₂α; grind)
      have hw := bad1W_of_cover X₂ X₁ (mem_inter.2 ⟨mem_insert_of_mem hjβ, mem_insert_self _ _⟩)
        (mem_union_right _ (mem_insert_self _ _)) (fun x hx ↦ by
          simp only [mem_inter, mem_union, mem_insert, hαi, hαj]
          grind)
        (le_trans hc (card_le_card fun w hw ↦ by
          simp only [mem_inter, mem_erase] at hw ⊢
          exact ⟨hw.1.1, mem_insert_of_mem hw.1.2, mem_insert_of_mem hw.2⟩))
        (le_trans hi1.1.2.2.1 (card_le_card fun w hw ↦ by
          refine mem_erase.2 ⟨fun e ↦ hjα (e ▸ hw), mem_union_left _ (mem_insert_of_mem hw)⟩))
      have hmin := hj.2 _ _ hw
      have hsub : ((insert i βi ∩ insert j βj).erase j) ⊆ (βi.erase j) ∩ βj := by
        intro w hw
        simp only [mem_erase, mem_inter, mem_insert] at hw ⊢
        rw [hαj] at hiα
        grind
      have := card_le_card hsub
      have := card_le_card (inter_subset_left (s₁ := βi.erase j) (s₂ := βj))
      omega
    have hge : 2 ≤ (αi ∩ βj).card := by
      have hsub : βj ⊆ ((βi.erase j) ∩ βj) ∪ (αi ∩ βj) := by
        intro w hw
        simp only [mem_union, mem_inter, mem_erase]
        rw [hαj] at hiα
        rcases hi1.1.mem_or (show w ≠ i from fun e ↦ hiα.2 (e ▸ hw)) with h | h
        · exact .inr ⟨h, hw⟩
        · exact .inl ⟨⟨fun e ↦ hjβj (e ▸ hw), h⟩, hw⟩
      have := card_le_add_of_subset_union hsub
      omega
    obtain ⟨x, hx, hxβ⟩ := exists_mem_notMem_of_card_lt_card
      (show ((βi.erase j) ∩ βj).card < (βi.erase j).card by omega)
    rw [mem_erase] at hx
    have hxβj : x ∉ βj := fun h ↦ hxβ (mem_inter.2 ⟨mem_erase.2 hx, h⟩)
    have := h3' ⟨x, hx.2, by rw [hαj]; exact ⟨hx.1, hxβj⟩,
      fun e ↦ hiβi (e ▸ hx.2), hx.1⟩
    omega
  · -- Case 2: `i ∈ βj`
    obtain ⟨x₁, hx₁β, hx₁j, hx₁αj⟩ := A6_i hF hi1.symm hj1.symm hjβ hiβ
    obtain ⟨x₂, hx₂β, hx₂i, hx₂αi⟩ := A6_i hF hj1.symm hi1.symm hiβ hjβ
    have h3' := A6_iii hF hi1.symm hj1.symm hjβ hiβ
    have hcl : ((βi.erase j) ∩ αj).card ≤ 1 := by
      by_contra! hc
      obtain ⟨c, hc'⟩ := card_pos.1 (by omega : 0 < ((βi.erase j) ∩ αj).card)
      simp only [mem_inter, mem_erase] at hc'
      have X₁ := hF.ci hi1.2.1 hj1.2.2 (a := i) (b := c) (mem_insert_self _ _)
        (mem_insert_of_mem hiβ) (by rw [mem_insert, hαi]; grind)
        (by rw [mem_insert]; rw [hαj] at hc'; grind)
      have X₂ := hF.ri hi1.2.2 hj1.2.1 (a := j) (b := x₂) (mem_insert_of_mem hjβ)
        (mem_insert_self _ _) (by rw [mem_insert]; rw [hαi] at hx₂αi; grind)
        (by rw [mem_insert, hαj]; grind)
      have hw := bad1W_of_cover X₂ X₁ (mem_inter.2 ⟨mem_insert_of_mem hjβ, mem_insert_self _ _⟩)
        (mem_union_right _ (mem_insert_self _ _)) (fun x hx ↦ by
          simp only [mem_inter, mem_union, mem_insert, hαi, hαj]
          grind)
        (le_trans hc (card_le_card fun w hw ↦ by
          simp only [mem_inter, mem_erase] at hw ⊢
          exact ⟨hw.1.1, mem_insert_of_mem hw.1.2, mem_insert_of_mem hw.2⟩))
        (le_trans hi1.1.2.2.1 (card_le_card fun w hw ↦ by
          refine mem_erase.2 ⟨fun e ↦ hjα (e ▸ hw), mem_union_left _ (mem_insert_of_mem hw)⟩))
      have hmin := hj.2 _ _ hw
      have hsub : ((insert i βi ∩ insert j αj).erase j) ⊆ (βi.erase j) ∩ αj := by
        intro w hw
        simp only [mem_erase, mem_inter, mem_insert] at hw ⊢
        have := hj1.1.not_both (x := i)
        grind
      have := card_le_card hsub
      have := card_le_card (inter_subset_left (s₁ := βi.erase j) (s₂ := αj))
      omega
    have hge : 2 ≤ (αi ∩ αj).card := by
      have hsub : αj ⊆ ((βi.erase j) ∩ αj) ∪ (αi ∩ αj) := by
        intro w hw
        simp only [mem_union, mem_inter, mem_erase]
        rcases hi1.1.mem_or (show w ≠ i from fun e ↦ hj1.1.not_both (e ▸ hw) hiβ) with h | h
        · exact .inr ⟨h, hw⟩
        · exact .inl ⟨⟨fun e ↦ hj1.1.notMem_left (e ▸ hw), h⟩, hw⟩
      have := card_le_add_of_subset_union hsub
      have := hj.card_le
      omega
    obtain ⟨x, hx, hxα⟩ := exists_mem_notMem_of_card_lt_card
      (show ((βi.erase j) ∩ αj).card < (βi.erase j).card by omega)
    rw [mem_erase] at hx
    have hxαj : x ∉ αj := fun h ↦ hxα (mem_inter.2 ⟨mem_erase.2 hx, h⟩)
    have := h3' ⟨x, hx.2, (hj1.1.mem_or hx.1).resolve_left hxαj,
      fun e ↦ hiβi (e ▸ hx.2), hx.1⟩
    omega

/-- The minimality step of Lemma A.8(i). -/
theorem A8_core (hF : IsLoewyFamily F) {i j : m} {αi βi αj βj : Finset m}
    (hi1 : Bad1W F i αi βi) (hj : MinW F j αj βj) (hji : j ∈ αi) (hij : i ∈ αj)
    (hx : ∃ x ∈ αj, x ≠ i ∧ x ∈ βi) (h : 2 ≤ ((αi.erase j) ∩ βj).card) : βj ⊆ αi := by
  have hj1 := hj.1
  obtain ⟨x, hxα, hxi, hxβ⟩ := hx
  have hαi := hi1.1.iff_left
  have hαj := hj1.1.iff_left
  obtain ⟨c, hc⟩ := card_pos.1 (by omega : 0 < ((αi.erase j) ∩ βj).card)
  simp only [mem_inter, mem_erase] at hc
  have hci := hc.1.2
  rw [hαi] at hci
  have hxα' := hxα
  rw [hαj] at hxα'
  have hij' := hij
  rw [hαj] at hij'
  have X₁ := hF.ci hi1.2.2 hj1.2.1 (a := i) (b := c) (mem_insert_self _ _)
    (mem_insert_of_mem hij) (by rw [mem_insert]; grind) (by rw [mem_insert, hαj]; grind)
  have X₂ := hF.ri hi1.2.1 hj1.2.2 (a := j) (b := x) (mem_insert_of_mem hji)
    (mem_insert_self _ _) (by rw [mem_insert, hαi]; grind) (by rw [mem_insert]; grind)
  have hw := bad1W_of_cover X₂ X₁ (mem_inter.2 ⟨mem_insert_of_mem hji, mem_insert_self _ _⟩)
    (mem_union_right _ (mem_insert_self _ _)) (fun w hw ↦ by
      simp only [mem_inter, mem_union, mem_insert, hαi, hαj]
      grind)
    (le_trans h (card_le_card fun w hw ↦ by
      simp only [mem_inter, mem_erase] at hw ⊢
      exact ⟨hw.1.1, mem_insert_of_mem hw.1.2, mem_insert_of_mem hw.2⟩))
    (le_trans hi1.1.2.2.2 (card_le_card fun w hw ↦ by
      refine mem_erase.2 ⟨fun e ↦ hi1.1.not_both hji (e ▸ hw),
        mem_union_left _ (mem_insert_of_mem hw)⟩))
  have hmin := hj.2 _ _ hw
  have hsub : ((insert i αi ∩ insert j βj).erase j) ⊆ (αi.erase j) ∩ βj := by
    intro w hw
    simp only [mem_erase, mem_inter, mem_insert] at hw ⊢
    grind
  have heq := eq_of_subset_of_card_le (inter_subset_right (s₁ := αi.erase j) (s₂ := βj))
    ((hmin.trans (card_le_card hsub)))
  intro w hw
  rw [← heq] at hw
  exact (mem_erase.1 (mem_inter.1 hw).1).2

/-- **Lemma A.8(i).** If `βi`, `βj` are minimal, `|βi| ≤ |βj|` and `i ∈ αj`, then `i`, `j` are
stable (`βi ∩ βj = ∅`), or `|βi| = |βj| = 2` and `|βi ∩ βj| = 1`. -/
theorem A8_i (hF : IsLoewyFamily F) {i j : m} {αi βi αj βj : Finset m} (hi : MinW F i αi βi)
    (hj : MinW F j αj βj) (hij : i ≠ j) (hle : βi.card ≤ βj.card) (hiα : i ∈ αj) :
    Disjoint βi βj ∨ (βi.card = 2 ∧ βj.card = 2 ∧ (βi ∩ βj).card = 1) := by
  have hjα := A7 hF hi hj hij hle
  have hi1 := hi.1
  have hj1 := hj.1
  obtain ⟨x₁, hx₁α, hx₁j, hx₁β⟩ := A6_i hF hi1 hj1 hjα hiα
  obtain ⟨x₂, hx₂α, hx₂i, hx₂β⟩ := A6_i hF hj1 hi1 hiα hjα
  have h3 := A6_iii hF hi1 hj1 hjα hiα
  by_cases h1 : 2 ≤ ((αi.erase j) ∩ βj).card
  · have := A8_core hF hi1 hj hjα hiα ⟨x₂, hx₂α, hx₂i, hx₂β⟩ h1
    exact .inl (disjoint_left.2 fun w hwi hwj ↦ hi1.1.not_both (this hwj) hwi)
  by_cases h2 : 2 ≤ ((αj.erase i) ∩ βi).card
  · have := A8_core hF hj1 hi hiα hjα ⟨x₁, hx₁α, hx₁j, hx₁β⟩ h2
    exact .inl (disjoint_left.2 fun w hwi hwj ↦ hj1.1.not_both (this hwi) hwj)
  push Not at h1 h2
  right
  have hα3 : 3 ≤ αj.card := three_le_of_mem hF hj1 hiα ⟨_, _, hi1⟩
  have hαe : (αj.erase i).card + 1 = αj.card := card_erase_add_one hiα
  obtain ⟨x, hx, hxβ⟩ := exists_mem_notMem_of_card_lt_card
    (show ((αj.erase i) ∩ βi).card < (αj.erase i).card by omega)
  rw [mem_erase] at hx
  have hxβi : x ∉ βi := fun h ↦ hxβ (mem_inter.2 ⟨mem_erase.2 hx, h⟩)
  have hc := h3 ⟨x, (hi1.1.mem_or hx.1).resolve_right hxβi, hx.2, hx.1,
    fun e ↦ hj1.1.notMem_left (e ▸ hx.2)⟩
  have hs₁ : βi ⊆ ((αj.erase i) ∩ βi) ∪ (βi ∩ βj) := by
    intro w hw
    have hwi : w ≠ i := fun e ↦ hi1.1.notMem_right (e ▸ hw)
    have hwj : w ≠ j := fun e ↦ hi1.1.not_both (e ▸ hjα) hw
    rcases hj1.1.mem_or hwj with h | h
    · exact mem_union_left _ (mem_inter.2 ⟨mem_erase.2 ⟨hwi, h⟩, hw⟩)
    · exact mem_union_right _ (mem_inter.2 ⟨hw, h⟩)
  have hs₂ : βj ⊆ ((αi.erase j) ∩ βj) ∪ (βi ∩ βj) := by
    intro w hw
    have hwj : w ≠ j := fun e ↦ hj1.1.notMem_right (e ▸ hw)
    have hwi : w ≠ i := fun e ↦ hj1.1.not_both (e ▸ hiα) hw
    rcases hi1.1.mem_or hwi with h | h
    · exact mem_union_left _ (mem_inter.2 ⟨mem_erase.2 ⟨hwj, h⟩, hw⟩)
    · exact mem_union_right _ (mem_inter.2 ⟨h, hw⟩)
  have := card_le_add_of_subset_union hs₁
  have := card_le_add_of_subset_union hs₂
  have := hi1.1.2.2.2
  have := hj1.1.2.2.2
  omega

/-- **Lemma A.8(ii).** If `βi`, `βj` are minimal, `|βi| ≤ |βj|` and `i ∈ βj`, then `i`, `j` are
stable (`βi ∩ αj = ∅`), or `|βi| = 2` and `|αj ∩ βi| = |βi ∩ (βj \ {i})| = 1`. -/
theorem A8_ii (hF : IsLoewyFamily F) {i j : m} {αi βi αj βj : Finset m} (hi : MinW F i αi βi)
    (hj : MinW F j αj βj) (hij : i ≠ j) (hle : βi.card ≤ βj.card) (hiβ : i ∈ βj) :
    Disjoint βi αj ∨
      (βi.card = 2 ∧ (αj ∩ βi).card = 1 ∧ (βi ∩ βj.erase i).card = 1) := by
  have hjα := A7 hF hi hj hij hle
  have hi1 := hi.1
  have hj1 := hj.1
  have hαi := hi1.1.iff_left
  have hαj := hj1.1.iff_left
  obtain ⟨x₁, hx₁α, hx₁j, hx₁αj⟩ := A6_i hF hi1 hj1.symm hjα hiβ
  obtain ⟨x₂, hx₂β, hx₂i, hx₂βi⟩ := A6_i hF hj1.symm hi1 hiβ hjα
  have h3 := A6_iii hF hi1 hj1.symm hjα hiβ
  by_cases h1 : 2 ≤ (βi ∩ βj.erase i).card
  · left
    obtain ⟨c, hc⟩ := card_pos.1 (by omega : 0 < (βi ∩ βj.erase i).card)
    simp only [mem_inter, mem_erase] at hc
    have hcj : c ≠ j := fun e ↦ hi1.1.not_both (e ▸ hjα) hc.1
    have hx₁α' := hx₁α
    rw [hαi] at hx₁α'
    have X₁ := hF.ci hi1.2.1 hj1.2.1 (a := j) (b := c) (mem_insert_of_mem hjα)
      (mem_insert_self _ _) (by rw [mem_insert, hαi]; grind) (by rw [mem_insert, hαj]; grind)
    have X₂ := hF.ri hi1.2.2 hj1.2.2 (a := i) (b := x₁) (mem_insert_self _ _)
      (mem_insert_of_mem hiβ) (by rw [mem_insert]; grind)
      (by rw [mem_insert]; rw [hαj] at hx₁αj; grind)
    have hw := bad1W_of_cover X₂ X₁ (mem_inter.2 ⟨mem_insert_self _ _, mem_insert_of_mem hiβ⟩)
      (mem_union_left _ (mem_insert_self _ _)) (fun w hw ↦ by
        simp only [mem_inter, mem_union, mem_insert, hαi, hαj]
        grind)
      (le_trans h1 (card_le_card fun w hw ↦ by
        simp only [mem_inter, mem_erase] at hw ⊢
        exact ⟨hw.2.1, mem_insert_of_mem hw.1, mem_insert_of_mem hw.2.2⟩))
      (le_trans hi1.1.2.2.1 (card_le_card fun w hw ↦ by
        refine mem_erase.2 ⟨fun e ↦ hi1.1.notMem_left (e ▸ hw),
          mem_union_left _ (mem_insert_of_mem hw)⟩))
    have hmin := hi.2 _ _ hw
    have hsub : ((insert i βi ∩ insert j βj).erase i) ⊆ βi ∩ βj.erase i := by
      intro w hw
      simp only [mem_erase, mem_inter, mem_insert] at hw ⊢
      have := hi1.1.not_both (x := j) hjα
      grind
    have heq := eq_of_subset_of_card_le (inter_subset_left (s₁ := βi) (s₂ := βj.erase i))
      (hmin.trans (card_le_card hsub))
    refine disjoint_left.2 fun w hwi hwα ↦ ?_
    rw [← heq] at hwi
    exact hj1.1.not_both hwα (mem_erase.1 (mem_inter.1 hwi).2).2
  push Not at h1
  right
  have hβ3 : 3 ≤ βj.card := three_le_of_mem hF hj1.symm hiβ ⟨_, _, hi1⟩
  have hβe : (βj.erase i).card + 1 = βj.card := card_erase_add_one hiβ
  obtain ⟨x, hx, hxβ⟩ := exists_mem_notMem_of_card_lt_card
    (show (βi ∩ βj.erase i).card < (βj.erase i).card by omega)
  have hxβi : x ∉ βi := fun h ↦ hxβ (mem_inter.2 ⟨h, hx⟩)
  rw [mem_erase] at hx
  have hc := h3 ⟨x, (hi1.1.mem_or hx.1).resolve_right hxβi, hx.2, hx.1,
    fun e ↦ hj1.1.notMem_right (e ▸ hx.2)⟩
  have hs : βi ⊆ (βi ∩ αj) ∪ (βi ∩ βj.erase i) := by
    intro w hw
    have hwi : w ≠ i := fun e ↦ hi1.1.notMem_right (e ▸ hw)
    have hwj : w ≠ j := fun e ↦ hi1.1.not_both (e ▸ hjα) hw
    rcases hj1.1.mem_or hwj with h | h
    · exact mem_union_left _ (mem_inter.2 ⟨hw, h⟩)
    · exact mem_union_right _ (mem_inter.2 ⟨hw, mem_erase.2 ⟨hwi, h⟩⟩)
  have := card_le_add_of_subset_union hs
  have := hi1.1.2.2.2
  rw [inter_comm αj βi]
  omega

end Loewy

end Matrix
