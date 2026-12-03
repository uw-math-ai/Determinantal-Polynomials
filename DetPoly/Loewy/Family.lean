/-
Copyright (c) 2026 University of Washington Math AI Lab. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import Mathlib

/-!
# The combinatorics of Loewy's Appendix

Loewy (1986), Appendix. We work with an abstract family `F` of subsets of a finite set `N`
(for a matrix `A`, `F γ` says `rank A[γ, γᶜ] ≤ 1`) with three properties (`IsLoewyFamily`):

* `inter`, `union`: Loewy's Lemma 1 / Remark A.2 (row and column intersection): if `F X`, `F Y`,
  `X ∩ Y ≠ ∅` and `Xᶜ ∩ Yᶜ ≠ ∅`, then `F (X ∩ Y)` and `F (X ∪ Y)`;
* `nocut`: Loewy's Remark A.1: `F X` and `F Xᶜ` only if `X` or `Xᶜ` has at most one element.

Loewy's `(α; β) ∈ 𝒜` is `F α` with `|α|, |β| ≥ 2` and `β = αᶜ`.

A *bad index of type 1* (Remark A.3) is `i` with a partition `α ⊔ β` of `N \ {i}`, `|α|, |β| ≥ 2`,
such that `F ({i} ∪ α)` and `F ({i} ∪ β)`; *type 2* asks `F α` and `F β`. Type 2 for `F` is type 1
for the complemented family `γ ↦ F γᶜ` (`IsLoewyFamily.compl`), which is how we use Loewy's
"symmetry between `𝓑₁` and `𝓑₂`".
-/

@[expose] public section

namespace Matrix

namespace Loewy

open Finset

variable {m : Type*} [Fintype m] [DecidableEq m]

/-- Loewy's family of rank-one blocks (Lemma 1 and Remarks A.1, A.2). -/
structure IsLoewyFamily (F : Finset m → Prop) : Prop where
  inter : ∀ {X Y}, F X → F Y → (X ∩ Y).Nonempty → (Xᶜ ∩ Yᶜ).Nonempty → F (X ∩ Y)
  union : ∀ {X Y}, F X → F Y → (X ∩ Y).Nonempty → (Xᶜ ∩ Yᶜ).Nonempty → F (X ∪ Y)
  nocut : ∀ {X}, F X → F Xᶜ → X.card ≤ 1 ∨ Xᶜ.card ≤ 1

/-- `α ⊔ β = N \ {i}` with `|α|, |β| ≥ 2`. -/
def Part (i : m) (α β : Finset m) : Prop :=
  Disjoint α β ∧ α ∪ β = {i}ᶜ ∧ 2 ≤ α.card ∧ 2 ≤ β.card

/-- A witness that `i` is a bad index of type 1 (Loewy, (a.2)). -/
def Bad1W (F : Finset m → Prop) (i : m) (α β : Finset m) : Prop :=
  Part i α β ∧ F (insert i α) ∧ F (insert i β)

/-- A witness that `i` is a bad index of type 2 (Loewy, (a.3)). -/
def Bad2W (F : Finset m → Prop) (i : m) (α β : Finset m) : Prop :=
  Part i α β ∧ F α ∧ F β

/-- `i ∈ 𝓑₁`. -/
def Bad1 (F : Finset m → Prop) (i : m) : Prop := ∃ α β, Bad1W F i α β

/-- `i ∈ 𝓑₂`. -/
def Bad2 (F : Finset m → Prop) (i : m) : Prop := ∃ α β, Bad2W F i α β

/-- The complemented family, exchanging `𝓑₁` and `𝓑₂`. -/
def complFam (F : Finset m → Prop) : Finset m → Prop := fun X ↦ F Xᶜ

variable {F : Finset m → Prop}

/-! ### Basic facts -/

namespace Part

variable {i : m} {α β : Finset m}

theorem symm (h : Part i α β) : Part i β α :=
  ⟨h.1.symm, by rw [union_comm]; exact h.2.1, h.2.2.2, h.2.2.1⟩

theorem notMem_left (h : Part i α β) : i ∉ α := fun hi ↦ by
  have : i ∈ α ∪ β := mem_union_left _ hi
  rw [h.2.1] at this
  simp at this

theorem notMem_right (h : Part i α β) : i ∉ β := h.symm.notMem_left

theorem mem_or (h : Part i α β) {x : m} (hx : x ≠ i) : x ∈ α ∨ x ∈ β := by
  have : x ∈ α ∪ β := by rw [h.2.1]; simpa using hx
  exact mem_union.1 this

theorem not_both (h : Part i α β) {x : m} (h₁ : x ∈ α) (h₂ : x ∈ β) : False :=
  disjoint_left.1 h.1 h₁ h₂

/-- Membership in `β` is non-membership in `insert i α`. -/
theorem mem_right_iff (h : Part i α β) (x : m) : x ∈ β ↔ x ∉ insert i α := by
  simp only [mem_insert, not_or]
  constructor
  · intro hx
    exact ⟨fun e ↦ h.notMem_right (e ▸ hx), fun hα ↦ h.not_both hα hx⟩
  · rintro ⟨hxi, hxα⟩
    exact (h.mem_or hxi).resolve_left hxα

theorem mem_left_iff (h : Part i α β) (x : m) : x ∈ α ↔ x ∉ insert i β :=
  h.symm.mem_right_iff x

theorem iff_left (h : Part i α β) (x : m) : x ∈ α ↔ x ≠ i ∧ x ∉ β := by
  rw [h.mem_left_iff]
  simp

theorem card_add (h : Part i α β) : α.card + β.card + 1 = Fintype.card m := by
  have h₁ := card_union_of_disjoint h.1
  rw [h.2.1, card_compl, card_singleton] at h₁
  have : 1 ≤ Fintype.card m := Fintype.card_pos_iff.2 ⟨i⟩
  omega

theorem compl_insert_left (h : Part i α β) : (insert i α)ᶜ = β := by
  ext x
  rw [mem_compl, h.mem_right_iff]

theorem compl_insert_right (h : Part i α β) : (insert i β)ᶜ = α := h.symm.compl_insert_left

end Part

theorem Bad1W.symm {i : m} {α β : Finset m} (h : Bad1W F i α β) : Bad1W F i β α :=
  ⟨h.1.symm, h.2.2, h.2.1⟩

theorem Bad2W.symm {i : m} {α β : Finset m} (h : Bad2W F i α β) : Bad2W F i β α :=
  ⟨h.1.symm, h.2.2, h.2.1⟩

theorem bad2W_iff_bad1W_complFam {i : m} {α β : Finset m} :
    Bad2W F i α β ↔ Bad1W (complFam F) i α β := by
  constructor
  · rintro ⟨hp, hα, hβ⟩
    refine ⟨hp, ?_, ?_⟩
    · change F (insert i α)ᶜ
      rwa [hp.compl_insert_left]
    · change F (insert i β)ᶜ
      rwa [hp.compl_insert_right]
  · rintro ⟨hp, hα, hβ⟩
    refine ⟨hp, ?_, ?_⟩
    · have : F (insert i β)ᶜ := hβ
      rwa [hp.compl_insert_right] at this
    · have : F (insert i α)ᶜ := hα
      rwa [hp.compl_insert_left] at this

theorem bad2_iff_bad1_complFam {i : m} : Bad2 F i ↔ Bad1 (complFam F) i := by
  simp only [Bad2, Bad1, bad2W_iff_bad1W_complFam]

theorem bad1_complFam_iff {i : m} : Bad1 (complFam F) i ↔ Bad2 F i := bad2_iff_bad1_complFam.symm

theorem complFam_complFam : complFam (complFam F) = F := by
  funext X
  simp [complFam]

theorem bad2_complFam_iff {i : m} : Bad2 (complFam F) i ↔ Bad1 F i := by
  rw [bad2_iff_bad1_complFam, complFam_complFam]

namespace IsLoewyFamily

theorem compl (hF : IsLoewyFamily F) : IsLoewyFamily (complFam F) where
  inter {X Y} hX hY h₁ h₂ := by
    change F (X ∩ Y)ᶜ
    rw [compl_inter]
    exact hF.union hX hY h₂ (by simpa using h₁)
  union {X Y} hX hY h₁ h₂ := by
    change F (X ∪ Y)ᶜ
    rw [compl_union]
    exact hF.inter hX hY h₂ (by simpa using h₁)
  nocut {X} hX hXc := by
    have := hF.nocut (X := Xᶜ) hX (by simpa [complFam] using hXc)
    rw [compl_compl] at this
    exact this.symm

/-- Row intersection with explicit witnesses. -/
theorem ri (hF : IsLoewyFamily F) {X Y : Finset m} (hX : F X) (hY : F Y) {a b : m}
    (haX : a ∈ X) (haY : a ∈ Y) (hbX : b ∉ X) (hbY : b ∉ Y) : F (X ∩ Y) :=
  hF.inter hX hY ⟨a, mem_inter.2 ⟨haX, haY⟩⟩ ⟨b, by simp [hbX, hbY]⟩

/-- Column intersection with explicit witnesses. -/
theorem ci (hF : IsLoewyFamily F) {X Y : Finset m} (hX : F X) (hY : F Y) {a b : m}
    (haX : a ∈ X) (haY : a ∈ Y) (hbX : b ∉ X) (hbY : b ∉ Y) : F (X ∪ Y) :=
  hF.union hX hY ⟨a, mem_inter.2 ⟨haX, haY⟩⟩ ⟨b, by simp [hbX, hbY]⟩

/-- Remark A.1: no member of the family has a complement in the family, if both have at least
two elements. -/
theorem false_of_compl (hF : IsLoewyFamily F) {X Y : Finset m} (hX : F X) (hY : F Y)
    (hXY : ∀ x, x ∈ Y ↔ x ∉ X) (h₁ : 2 ≤ X.card) (h₂ : 2 ≤ Y.card) : False := by
  have : Y = Xᶜ := by
    ext x
    rw [hXY, mem_compl]
  subst this
  rcases hF.nocut hX hY with h | h <;> omega

end IsLoewyFamily

omit [Fintype m] [DecidableEq m] in
/-- Two distinct elements give cardinality at least two. -/
theorem two_le_card_of_mem {s : Finset m} {a b : m} (ha : a ∈ s) (hb : b ∈ s) (hab : a ≠ b) :
    2 ≤ s.card :=
  one_lt_card.2 ⟨a, ha, b, hb, hab⟩

end Loewy

end Matrix
