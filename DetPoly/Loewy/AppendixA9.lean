/-
Copyright (c) 2026 University of Washington Math AI Lab. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import Mathlib

/-!
# Loewy's Appendix, Lemma A.9: a counting lemma for stable partitions

Let `S` be a finite set and `I ⊆ S` a set of `p ≥ 1` *centers*; each center `k` comes with a
partition `φ k ⊔ ψ k = S \ {k}` with both sides of size `≥ 2`. Assume

* (ii) any two centers `k ≠ l` are *stable*: the side of `k` not containing `l` and the side of `l`
  not containing `k` are disjoint (equivalent to Loewy's definition);
* (iii) there are no centers `k, l` with sides `X, Y` such that `{k} ∪ X` and `{l} ∪ Y` partition
  `S` (Loewy: no partition `(φ; ψ)` with both `(φ; ψ)` and `(ψ; φ)` in `𝓕`).

Then `|S| ≥ 2p + 3` (`A9`). The proof is Loewy's induction: a smallest side `A` (of a center
`k₁`) lies inside the side of every other center that contains `k₁`, strictly by (iii); deleting
`k₁` and an element `u₁ ∈ A` gives a system with `p - 1` centers on `|S| - 2` points.

All hypotheses are stated for "a side" of a center, so Loewy's "by the symmetry between `φ_k`
and `ψ_k`" is free.
-/

@[expose] public section

namespace Matrix

namespace Loewy

open Finset

variable {m : Type*} [DecidableEq m]

/-- `X` is one of the two sides of the center `k`. -/
def IsSideOf (φ ψ : m → Finset m) (k : m) (X : Finset m) : Prop := X = φ k ∨ X = ψ k

/-- The hypotheses of Lemma A.9. -/
structure StableSystem (S I : Finset m) (φ ψ : m → Finset m) : Prop where
  sub : I ⊆ S
  disj : ∀ k ∈ I, Disjoint (φ k) (ψ k)
  cover : ∀ k ∈ I, φ k ∪ ψ k = S.erase k
  card_φ : ∀ k ∈ I, 2 ≤ (φ k).card
  card_ψ : ∀ k ∈ I, 2 ≤ (ψ k).card
  stable : ∀ k ∈ I, ∀ l ∈ I, k ≠ l → ∀ A, IsSideOf φ ψ k A → l ∉ A →
    ∀ B, IsSideOf φ ψ l B → k ∉ B → Disjoint A B
  norev : ∀ k ∈ I, ∀ l ∈ I, ∀ X, IsSideOf φ ψ k X → ∀ Y, IsSideOf φ ψ l Y →
    Disjoint (insert k X) (insert l Y) → insert k X ∪ insert l Y ≠ S

omit [DecidableEq m] in
theorem two_le_card_of_mem' {s : Finset m} {a b : m} (ha : a ∈ s) (hb : b ∈ s) (hab : a ≠ b) :
    2 ≤ s.card :=
  one_lt_card.2 ⟨a, ha, b, hb, hab⟩

namespace StableSystem

variable {S I : Finset m} {φ ψ : m → Finset m}

theorem card_side (h : StableSystem S I φ ψ) {k : m} (hk : k ∈ I) {X : Finset m}
    (hX : IsSideOf φ ψ k X) : 2 ≤ X.card := by
  rcases hX with rfl | rfl
  · exact h.card_φ k hk
  · exact h.card_ψ k hk

theorem side_sub (h : StableSystem S I φ ψ) {k : m} (hk : k ∈ I) {X : Finset m}
    (hX : IsSideOf φ ψ k X) : X ⊆ S.erase k := by
  rw [← h.cover k hk]
  rcases hX with rfl | rfl
  · exact subset_union_left
  · exact subset_union_right

/-- The other side of a center. -/
theorem other_side (h : StableSystem S I φ ψ) {k : m} (hk : k ∈ I) {X : Finset m}
    (hX : IsSideOf φ ψ k X) : ∃ Y, IsSideOf φ ψ k Y ∧ Disjoint X Y ∧ X ∪ Y = S.erase k := by
  rcases hX with rfl | rfl
  · exact ⟨ψ k, .inr rfl, h.disj k hk, h.cover k hk⟩
  · exact ⟨φ k, .inl rfl, (h.disj k hk).symm, by rw [union_comm]; exact h.cover k hk⟩

/-- Every point of `S \ {k}` lies in a side of `k` and outside the other side. -/
theorem exists_side_mem (h : StableSystem S I φ ψ) {k z : m} (hk : k ∈ I) (hz : z ∈ S)
    (hzk : z ≠ k) : ∃ X Y, IsSideOf φ ψ k X ∧ IsSideOf φ ψ k Y ∧ z ∈ X ∧ z ∉ Y ∧
      Disjoint X Y ∧ X ∪ Y = S.erase k := by
  have : z ∈ φ k ∪ ψ k := by rw [h.cover k hk]; exact mem_erase.2 ⟨hzk, hz⟩
  rcases mem_union.1 this with h' | h'
  · exact ⟨φ k, ψ k, .inl rfl, .inr rfl, h', disjoint_left.1 (h.disj k hk) h',
      h.disj k hk, h.cover k hk⟩
  · exact ⟨ψ k, φ k, .inr rfl, .inl rfl, h', disjoint_right.1 (h.disj k hk) h',
      (h.disj k hk).symm, by rw [union_comm]; exact h.cover k hk⟩

end StableSystem

/-- **Lemma A.9.** A stable system with `p ≥ 1` centers on `S` has `|S| ≥ 2p + 3`. -/
theorem A9 (p : ℕ) : ∀ (S I : Finset m) (φ ψ : m → Finset m), I.card = p + 1 →
    StableSystem S I φ ψ → 2 * I.card + 3 ≤ S.card := by
  induction p with
  | zero =>
    intro S I φ ψ hI h
    obtain ⟨k, rfl⟩ := card_eq_one.1 hI
    have hk : k ∈ ({k} : Finset m) := mem_singleton_self k
    have h1 := card_union_of_disjoint (h.disj k hk)
    rw [h.cover k hk] at h1
    have := card_erase_add_one (h.sub hk)
    have := h.card_φ k hk
    have := h.card_ψ k hk
    simp only [card_singleton]
    omega
  | succ p ih =>
    intro S I φ ψ hI h
    classical
    -- a smallest side `A`, of the center `k₁`
    obtain ⟨k₀, hk₀⟩ := card_pos.1 (by omega : 0 < I.card)
    obtain ⟨⟨k₁, b⟩, hmem, hmin⟩ := (I ×ˢ (univ : Finset Bool)).exists_min_image
      (fun q ↦ (if q.2 then φ q.1 else ψ q.1).card) ⟨(k₀, true), by simp [hk₀]⟩
    simp only [mem_product, mem_univ, and_true] at hmem
    set A := if b then φ k₁ else ψ k₁ with hAdef
    have hA : IsSideOf φ ψ k₁ A := by cases b <;> simp [A, IsSideOf]
    have hAmin : ∀ l ∈ I, ∀ C, IsSideOf φ ψ l C → A.card ≤ C.card := by
      rintro l hl C (rfl | rfl)
      · exact hmin (l, true) (by simp [hl])
      · exact hmin (l, false) (by simp [hl])
    obtain ⟨B, hB, hAB, hABu⟩ := h.other_side hmem hA
    have hAS := h.side_sub hmem hA
    have hA2 := h.card_side hmem hA
    -- every other center lies in `B`
    have hlB : ∀ l ∈ I, l ≠ k₁ → l ∈ B := by
      intro l hl hlk
      by_contra hlB
      have hlA : l ∈ A := by
        have : l ∈ A ∪ B := by rw [hABu]; exact mem_erase.2 ⟨hlk, h.sub hl⟩
        exact (mem_union.1 this).resolve_right hlB
      obtain ⟨Z, Z', hZ, hZ', hk₁Z, hk₁Z', hZZ', hZu⟩ :=
        h.exists_side_mem hl (h.sub hmem) (Ne.symm hlk)
      have hd := h.stable k₁ hmem l hl (Ne.symm hlk) B hB hlB Z' hZ' hk₁Z'
      have hsub : Z' ⊆ A.erase l := by
        intro w hw
        have hw' := h.side_sub hl hZ' hw
        rw [mem_erase] at hw' ⊢
        refine ⟨hw'.1, ?_⟩
        have : w ∈ A ∪ B := by
          rw [hABu]; exact mem_erase.2 ⟨fun e ↦ hk₁Z' (e ▸ hw), hw'.2⟩
        exact (mem_union.1 this).resolve_right fun hwB ↦ disjoint_left.1 hd hwB hw
      have h₁ := card_le_card hsub
      have h₂ := card_erase_add_one hlA
      have h₃ := hAmin l hl Z' hZ'
      omega
    -- `A` lies in the side of every other center that contains `k₁`
    have hside : ∀ l ∈ I, l ≠ k₁ → ∀ Z, IsSideOf φ ψ l Z →
        (k₁ ∉ Z → Disjoint A Z) ∧ (k₁ ∈ Z → A ⊆ Z) := by
      intro l hl hlk Z hZ
      have hlA : l ∉ A := fun h' ↦ disjoint_left.1 hAB h' (hlB l hl hlk)
      have key : ∀ Z, IsSideOf φ ψ l Z → k₁ ∉ Z → Disjoint A Z := fun Z hZ hk ↦
        h.stable k₁ hmem l hl (Ne.symm hlk) A hA hlA Z hZ hk
      refine ⟨key Z hZ, fun hk ↦ ?_⟩
      obtain ⟨Z', hZ', hZZ', hZu⟩ := h.other_side hl hZ
      have hd := key Z' hZ' (fun h' ↦ disjoint_left.1 hZZ' hk h')
      intro w hw
      have : w ∈ Z ∪ Z' := by
        rw [hZu]
        exact mem_erase.2 ⟨fun e ↦ hlA (e ▸ hw), (mem_erase.1 (hAS hw)).2⟩
      exact (mem_union.1 this).resolve_right fun h' ↦ disjoint_left.1 hd hw h'
    -- strictly, by (iii)
    have hstrict : ∀ l ∈ I, l ≠ k₁ → ∀ Z, IsSideOf φ ψ l Z → k₁ ∈ Z →
        ∃ e ∈ Z, e ≠ k₁ ∧ e ∉ A := by
      intro l hl hlk Z hZ hk
      by_contra! hc
      have hZA : Z = insert k₁ A := by
        refine le_antisymm (fun w hw ↦ ?_) (insert_subset hk ((hside l hl hlk Z hZ).2 hk))
        by_cases hw' : w = k₁
        · exact hw' ▸ mem_insert_self _ _
        · exact mem_insert_of_mem (hc w hw hw')
      obtain ⟨Z', hZ', hZZ', hZu⟩ := h.other_side hl hZ
      refine h.norev k₁ hmem l hl A hA Z' hZ' ?_ ?_
      · rw [← hZA, disjoint_insert_right]
        exact ⟨fun h' ↦ (mem_erase.1 (h.side_sub hl hZ h')).1 rfl, hZZ'⟩
      · rw [← hZA, union_insert, hZu, insert_erase (h.sub hl)]
    -- delete `k₁` and `u₁ ∈ A`
    obtain ⟨u₁, hu₁, u₂, hu₂, hu₁₂⟩ := one_lt_card.1 hA2
    have hu₁k : u₁ ≠ k₁ := (mem_erase.1 (hAS hu₁)).1
    have hu₂k : u₂ ≠ k₁ := (mem_erase.1 (hAS hu₂)).1
    have hlu : ∀ l ∈ I, l ≠ k₁ → l ≠ u₁ ∧ l ≠ u₂ := fun l hl hlk ↦
      ⟨fun e ↦ disjoint_left.1 hAB (e ▸ hu₁) (hlB l hl hlk),
        fun e ↦ disjoint_left.1 hAB (e ▸ hu₂) (hlB l hl hlk)⟩
    set S' := (S.erase k₁).erase u₁ with hS'
    set φ' : m → Finset m := fun k ↦ ((φ k).erase k₁).erase u₁ with hφ'
    set ψ' : m → Finset m := fun k ↦ ((ψ k).erase k₁).erase u₁ with hψ'
    have hside' : ∀ k X', IsSideOf φ' ψ' k X' →
        ∃ X, IsSideOf φ ψ k X ∧ X' = (X.erase k₁).erase u₁ := by
      rintro k X' (rfl | rfl)
      · exact ⟨φ k, .inl rfl, rfl⟩
      · exact ⟨ψ k, .inr rfl, rfl⟩
    -- the deleted side containing `k₁` keeps two points
    have hcard' : ∀ l ∈ I, l ≠ k₁ → ∀ X, IsSideOf φ ψ l X →
        2 ≤ ((X.erase k₁).erase u₁).card := by
      intro l hl hlk X hX
      by_cases hk : k₁ ∈ X
      · obtain ⟨e, he, hek, heA⟩ := hstrict l hl hlk X hX hk
        have hu₂X := (hside l hl hlk X hX).2 hk hu₂
        refine two_le_card_of_mem' (a := u₂) (b := e) ?_ ?_ ?_
        · exact mem_erase.2 ⟨hu₁₂.symm, mem_erase.2 ⟨hu₂k, hu₂X⟩⟩
        · exact mem_erase.2 ⟨fun e' ↦ heA (e' ▸ hu₁), mem_erase.2 ⟨hek, he⟩⟩
        · exact fun e' ↦ heA (e' ▸ hu₂)
      · have hu₁X : u₁ ∉ X := fun h' ↦ disjoint_left.1 ((hside l hl hlk X hX).1 hk) hu₁ h'
        rw [erase_eq_of_notMem hk, erase_eq_of_notMem hu₁X]
        exact h.card_side hl hX
    have h' : StableSystem S' (I.erase k₁) φ' ψ' := by
      refine ⟨fun l hl ↦ ?_, fun k hk ↦ ?_, fun k hk ↦ ?_, fun k hk ↦ ?_, fun k hk ↦ ?_,
        fun k hk l hl hkl A' hA' hlA' B' hB' hkB' ↦ ?_, fun k hk l hl X' hX' Y' hY' hd hu ↦ ?_⟩
      · rw [mem_erase] at hl
        exact mem_erase.2 ⟨(hlu l hl.2 hl.1).1, mem_erase.2 ⟨hl.1, h.sub hl.2⟩⟩
      · exact disjoint_of_subset_left ((erase_subset _ _).trans (erase_subset _ _))
          (disjoint_of_subset_right ((erase_subset _ _).trans (erase_subset _ _))
            (h.disj k (mem_of_mem_erase hk)))
      · simp only [φ', ψ', ← erase_union_distrib, h.cover k (mem_of_mem_erase hk), S']
        rw [erase_right_comm (s := S), erase_right_comm (s := S.erase k₁)]
      · exact hcard' k (mem_of_mem_erase hk) (ne_of_mem_erase hk) (φ k) (.inl rfl)
      · exact hcard' k (mem_of_mem_erase hk) (ne_of_mem_erase hk) (ψ k) (.inr rfl)
      · obtain ⟨A₀, hA₀, rfl⟩ := hside' k A' hA'
        obtain ⟨B₀, hB₀, rfl⟩ := hside' l B' hB'
        have hlk := hlu l (mem_of_mem_erase hl) (ne_of_mem_erase hl)
        have hkk := hlu k (mem_of_mem_erase hk) (ne_of_mem_erase hk)
        have hd := h.stable k (mem_of_mem_erase hk) l (mem_of_mem_erase hl) hkl A₀ hA₀
          (fun h'' ↦ hlA' (mem_erase.2 ⟨hlk.1, mem_erase.2 ⟨ne_of_mem_erase hl, h''⟩⟩)) B₀ hB₀
          (fun h'' ↦ hkB' (mem_erase.2 ⟨hkk.1, mem_erase.2 ⟨ne_of_mem_erase hk, h''⟩⟩))
        exact disjoint_of_subset_left ((erase_subset _ _).trans (erase_subset _ _))
          (disjoint_of_subset_right ((erase_subset _ _).trans (erase_subset _ _)) hd)
      · -- lift a reversed pair to `S`, using `u₂`, which lies in every side containing `k₁`
        have lift : ∀ k ∈ I.erase k₁, ∀ l ∈ I.erase k₁, ∀ X', IsSideOf φ' ψ' k X' →
            ∀ Y', IsSideOf φ' ψ' l Y' → Disjoint (insert k X') (insert l Y') →
            insert k X' ∪ insert l Y' = S' → u₂ ∈ insert k X' → False := by
          intro k hk l hl X' hX' Y' hY' hd hu hu₂X'
          obtain ⟨X, hX, rfl⟩ := hside' k X' hX'
          obtain ⟨Y, hY, rfl⟩ := hside' l Y' hY'
          have hk' := mem_of_mem_erase hk
          have hl' := mem_of_mem_erase hl
          have hkk₁ := ne_of_mem_erase hk
          have hlk₁ := ne_of_mem_erase hl
          have hu₂X : u₂ ∈ X := by
            rcases mem_insert.1 hu₂X' with e | h''
            · exact absurd e.symm (hlu k hk' hkk₁).2
            · exact (mem_erase.1 (mem_erase.1 h'').2).2
          have hk₁X : k₁ ∈ X := by
            by_contra hc
            exact disjoint_left.1 ((hside k hk' hkk₁ X hX).1 hc) hu₂ hu₂X
          have hAX := (hside k hk' hkk₁ X hX).2 hk₁X
          have hu₂Y : u₂ ∉ insert l ((Y.erase k₁).erase u₁) := disjoint_left.1 hd hu₂X'
          have hk₁Y : k₁ ∉ Y := by
            intro hc
            exact hu₂Y (mem_insert_of_mem (mem_erase.2 ⟨hu₁₂.symm, mem_erase.2 ⟨hu₂k,
              (hside l hl' hlk₁ Y hY).2 hc hu₂⟩⟩))
          have hu₁Y : u₁ ∉ Y := fun h'' ↦
            disjoint_left.1 ((hside l hl' hlk₁ Y hY).1 hk₁Y) hu₁ h''
          rw [erase_eq_of_notMem hk₁Y, erase_eq_of_notMem hu₁Y] at hd hu
          refine h.norev k hk' l hl' X hX Y hY ?_ ?_
          · rw [disjoint_left]
            intro w hw hw'
            by_cases hwk : w = k₁
            · subst hwk
              rcases mem_insert.1 hw' with e | h''
              · exact hlk₁ e.symm
              · exact hk₁Y h''
            by_cases hwu : w = u₁
            · subst hwu
              rcases mem_insert.1 hw' with e | h''
              · exact (hlu l hl' hlk₁).1 e.symm
              · exact hu₁Y h''
            refine disjoint_left.1 hd ?_ hw'
            rcases mem_insert.1 hw with e | h''
            · exact e ▸ mem_insert_self _ _
            · exact mem_insert_of_mem (mem_erase.2 ⟨hwu, mem_erase.2 ⟨hwk, h''⟩⟩)
          · apply le_antisymm
            · intro w hw
              rcases mem_union.1 hw with h'' | h''
              · rcases mem_insert.1 h'' with rfl | h''
                · exact h.sub hk'
                · exact (mem_erase.1 (h.side_sub hk' hX h'')).2
              · rcases mem_insert.1 h'' with rfl | h''
                · exact h.sub hl'
                · exact (mem_erase.1 (h.side_sub hl' hY h'')).2
            · intro w hw
              by_cases hwk : w = k₁
              · exact mem_union_left _ (mem_insert_of_mem (hwk ▸ hk₁X))
              by_cases hwu : w = u₁
              · exact mem_union_left _ (mem_insert_of_mem (hwu ▸ hAX hu₁))
              have : w ∈ S' := mem_erase.2 ⟨hwu, mem_erase.2 ⟨hwk, hw⟩⟩
              rw [← hu] at this
              rcases mem_union.1 this with h'' | h''
              · refine mem_union_left _ ?_
                rcases mem_insert.1 h'' with rfl | h''
                · exact mem_insert_self _ _
                · exact mem_insert_of_mem (mem_of_mem_erase (mem_of_mem_erase h''))
              · exact mem_union_right _ h''
        have hu₂S' : u₂ ∈ S' :=
          mem_erase.2 ⟨hu₁₂.symm, mem_erase.2 ⟨hu₂k, (mem_erase.1 (hAS hu₂)).2⟩⟩
        rw [← hu] at hu₂S'
        rcases mem_union.1 hu₂S' with h'' | h''
        · exact lift k hk l hl X' hX' Y' hY' hd hu h''
        · exact lift l hl k hk Y' hY' X' hX' hd.symm (by rw [union_comm]; exact hu) h''
    have hI' : (I.erase k₁).card = p + 1 := by rw [card_erase_of_mem hmem, hI]; rfl
    have := ih S' (I.erase k₁) φ' ψ' hI' h'
    have hS1 := card_erase_add_one (h.sub hmem)
    have hS2 := card_erase_add_one (mem_erase.2 ⟨hu₁k, (mem_erase.1 (hAS hu₁)).2⟩ :
      u₁ ∈ S.erase k₁)
    rw [hI', hS'] at this
    rw [hI]
    omega

end Loewy

end Matrix
