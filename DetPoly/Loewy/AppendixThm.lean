/-
Copyright (c) 2026 University of Washington Math AI Lab. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import DetPoly.Loewy.AppendixA6
public import DetPoly.Loewy.AppendixA9

/-!
# Loewy's Appendix, Theorem A.1, for an abstract family

`card_bad_le_family`: for a Loewy family on `n ≥ 5` points there are at most `n - 3` bad indices.
-/

@[expose] public section

namespace Matrix

namespace Loewy

open Finset

variable {m : Type*} [Fintype m] [DecidableEq m] {F : Finset m → Prop}

/-- **The case `n = 5`** (beginning of Loewy's Appendix): at most one index is in `𝓑₁`. -/
theorem bad1_n5 (hF : IsLoewyFamily F) (hn : Fintype.card m = 5) {i j : m} (hij : i ≠ j)
    (hi : Bad1 F i) (hj : Bad1 F j) : False := by
  obtain ⟨αi, βi, hi⟩ := hi
  obtain ⟨αj, βj, hj⟩ := hj
  have main : ∀ {αi βi αj βj : Finset m}, Bad1W F i αi βi → Bad1W F j αj βj → j ∈ αi →
      i ∈ αj → False := by
    intro αi βi αj βj hi hj hji hij
    have hci := hi.1.card_add
    have hcj := hj.1.card_add
    have hai : αi.card = 2 := by have := hi.1.2.2.1; have := hi.1.2.2.2; omega
    have haj : αj.card = 2 := by have := hj.1.2.2.1; have := hj.1.2.2.2; omega
    obtain ⟨z, hzα, hzj, hzβ⟩ := A6_i hF hi hj hji hij
    obtain ⟨w, hwα, hwi, hwβ⟩ := A6_i hF hj hi hij hji
    have hαi : αi = {j, z} := (eq_of_subset_of_card_le (by
      intro v hv; simp only [mem_insert, mem_singleton] at hv
      rcases hv with rfl | rfl <;> assumption) (by rw [hai, card_pair hzj.symm])).symm
    have hαj : αj = {i, w} := (eq_of_subset_of_card_le (by
      intro v hv; simp only [mem_insert, mem_singleton] at hv
      rcases hv with rfl | rfl <;> assumption) (by rw [haj, card_pair hwi.symm])).symm
    obtain ⟨hpi, hLi, hRi⟩ := hi
    obtain ⟨hpj, hLj, hRj⟩ := hj
    have hzi : z ≠ i := fun e ↦ hpi.notMem_left (e ▸ hzα)
    have hwj : w ≠ j := fun e ↦ hpj.notMem_left (e ▸ hwα)
    have hzw : z ≠ w := fun e ↦ hpj.not_both (e ▸ hwα) hzβ
    have hX := hF.ri hLi hRj (a := j) (b := w) (mem_insert_of_mem hji) (mem_insert_self _ _)
      (by simp only [mem_insert, not_or]; exact ⟨hwi, fun h ↦ hpi.not_both h hwβ⟩)
      (by simp only [mem_insert, not_or]; exact ⟨hwj, fun h ↦ hpj.not_both hwα h⟩)
    refine hF.false_of_compl hX hRi (fun v ↦ ?_)
      (two_le_card_of_mem (a := j) (b := z) (by simp [hji]) (by simp [hzα, hzβ]) hzj.symm)
      (le_trans hpi.2.2.2 (card_le_card (subset_insert _ _)))
    simp only [mem_insert, mem_inter, hpi.mem_right_iff, hpj.mem_right_iff, hαi, hαj,
      mem_singleton]
    grind
  rcases hi.1.mem_or hij.symm with hji | hji <;> rcases hj.1.mem_or hij with hij' | hij'
  · exact main hi hj hji hij'
  · exact main hi hj.symm hji hij'
  · exact main hi.symm hj hji hij'
  · exact main hi.symm hj.symm hji hij'

/-- Two type-1 bad indices cannot have the same two-element side. -/
theorem same_two_side (hF : IsLoewyFamily F) (hn : 6 ≤ Fintype.card m) {i j x y : m}
    {αi αj : Finset m} (hij : i ≠ j) (hxy : x ≠ y) (hi : Bad1W F i αi {x, y})
    (hj : Bad1W F j αj {x, y}) : False := by
  obtain ⟨hpi, hLi, hRi⟩ := hi
  obtain ⟨hpj, hLj, hRj⟩ := hj
  have hix : i ≠ x := fun e ↦ hpi.notMem_right (by simp [e])
  have hiy : i ≠ y := fun e ↦ hpi.notMem_right (by simp [e])
  have hjx : j ≠ x := fun e ↦ hpj.notMem_right (by simp [e])
  have hjy : j ≠ y := fun e ↦ hpj.notMem_right (by simp [e])
  obtain ⟨b, hbi, hbj, hbx, hby, -⟩ := exists_notMem_five hn i j x y y
  have hX := hF.ri hRi hRj (a := x) (b := b) (by simp) (by simp) (by simp [hbi, hbx, hby])
    (by simp [hbj, hbx, hby])
  refine hF.false_of_compl hX hLi (fun w ↦ ?_)
    (two_le_card_of_mem (a := x) (b := y) (by simp) (by simp) hxy)
    (le_trans hpi.2.2.1 (card_le_card (subset_insert _ _)))
  simp only [mem_insert, mem_inter, mem_singleton, hpi.iff_left]
  grind

open Classical in
/-- Two type-1 bad indices with two-element sides: Lemmas A.4 and A.5. -/
theorem two_sides_bound (hF : IsLoewyFamily F) (hn : 6 ≤ Fintype.card m) {i j x y u v : m}
    {αi αj : Finset m} (hij : i ≠ j) (hxy : x ≠ y) (huv : u ≠ v)
    (hi : Bad1W F i αi {x, y}) (hj : Bad1W F j αj {u, v}) :
    (univ.filter fun w ↦ Bad1 F w ∨ Bad2 F w).card ≤ Fintype.card m - 3 := by
  have hi' : Bad1W F i αi {y, x} := by rw [pair_comm]; exact hi
  have hj' : Bad1W F j αj {v, u} := by rw [pair_comm]; exact hj
  by_cases hux : u = x
  · subst hux
    by_cases hvy : v = y
    · subst hvy; exact (same_two_side hF hn hij hxy hi hj).elim
    · exact A4 hF hn hij hxy.symm (fun e ↦ hvy e.symm) huv hi' hj
  by_cases huy : u = y
  · subst huy
    by_cases hvx : v = x
    · subst hvx; exact (same_two_side hF hn hij hxy hi hj').elim
    · exact A4 hF hn hij hxy (fun e ↦ hvx e.symm) huv hi hj
  by_cases hvx : v = x
  · subst hvx
    exact A4 hF hn hij hxy.symm (fun e ↦ huy e.symm) huv.symm hi' hj'
  by_cases hvy : v = y
  · subst hvy
    exact A4 hF hn hij hxy (fun e ↦ hux e.symm) huv.symm hi hj'
  exact A5 hF hxy (fun e ↦ hux e.symm) (fun e ↦ hvx e.symm) (fun e ↦ huy e.symm)
    (fun e ↦ hvy e.symm) huv hi hj

/-- Stability of two minimal witnesses whose smaller side has at least three elements
(Lemma A.8, whose exceptional cases need a two-element side). -/
theorem stable_of_three (hF : IsLoewyFamily F) {k l : m} {αk βk αl βl : Finset m}
    (hk : MinW F k αk βk) (hl : MinW F l αl βl) (hkl : k ≠ l) (hle : βk.card ≤ βl.card)
    (h3 : 3 ≤ βk.card) : ∀ A, IsSideOf (fun z ↦ if z = k then αk else αl)
      (fun z ↦ if z = k then βk else βl) k A → l ∉ A →
    ∀ B, IsSideOf (fun z ↦ if z = k then αk else αl) (fun z ↦ if z = k then βk else βl) l B →
      k ∉ B → Disjoint A B := by
  intro A hA hlA B hB hkB
  have hlα := A7 hF hk hl hkl hle
  have hA' : A = βk := by
    rcases hA with rfl | rfl
    · simp only [ite_true] at hlA; exact absurd hlα hlA
    · simp
  simp only [IsSideOf, hkl.symm, ite_false] at hB
  subst hA'
  rcases hl.1.1.mem_or hkl with hkα | hkβ
  · rcases hB with rfl | rfl
    · exact absurd hkα hkB
    · rcases A8_i hF hk hl hkl hle hkα with h | h
      · exact h
      · omega
  · rcases hB with rfl | rfl
    · rcases A8_ii hF hk hl hkl hle hkβ with h | h
      · exact h
      · omega
    · exact absurd hkβ hkB

/-- Pairwise stability of minimal witnesses whose smaller sides have at least three elements. -/
theorem stable_family (hF : IsLoewyFamily F) {B : Finset m} {α β : m → Finset m}
    (hmin : ∀ i ∈ B, MinW F i (α i) (β i)) (h3 : ∀ i ∈ B, 3 ≤ (β i).card) :
    ∀ k ∈ B, ∀ l ∈ B, k ≠ l → ∀ A, IsSideOf α β k A → l ∉ A →
      ∀ C, IsSideOf α β l C → k ∉ C → Disjoint A C := by
  have key : ∀ k ∈ B, ∀ l ∈ B, k ≠ l → (β k).card ≤ (β l).card → ∀ A,
      IsSideOf α β k A → l ∉ A → ∀ C, IsSideOf α β l C → k ∉ C → Disjoint A C := by
    intro k hk l hl hkl hle A hA hlA C hC hkC
    exact stable_of_three hF (hmin k hk) (hmin l hl) hkl hle (h3 k hk) A
      (by simpa [IsSideOf] using hA) hlA C (by simpa [IsSideOf, hkl.symm] using hC) hkC
  intro k hk l hl hkl A hA hlA C hC hkC
  rcases le_total (β k).card (β l).card with hle | hle
  · exact key k hk l hl hkl hle A hA hlA C hC hkC
  · exact (key l hl k hk hkl.symm hle C hC hkC A hA hlA).symm

theorem MinW.notMem_side {i : m} {α β X : Finset m} (h : MinW F i α β) (hX : X = α ∨ X = β) :
    i ∉ X := by
  rcases hX with rfl | rfl
  · exact h.1.1.notMem_left
  · exact h.1.1.notMem_right

/-- **The hard subcase of Theorem A.1** (Loewy, pp. 60–63): `|β₁| = 2`, all other minimal sides
have at least three elements, and `|𝓑₁| ≥ 3`.

As Loewy, we delete `i₁` and one element `y'` of `β₁ = {x', y'}` and apply Lemma A.9 to the other
bad indices, after checking (with Loewy's argument) that all sides keep two elements. For
hypothesis (iii) of Lemma A.9 we use a shorter argument than Loewy's: let `{k} ∪ X` and
`{l} ∪ Y` partition `N \ {i₁, y'}`, with `x'` in the first. If `i₁ ∉ Y`, a column intersection
with `{i₁} ∪ β₁` and a row intersection with `{i₁} ∪ α₁` give complementary members of the
family. If `i₁ ∈ Y`, Lemma A.8 forces `Y = β_l`, `y' ∈ β_l`, `x' ∈ α_l`, hence `{k} ∪ X = α_l`;
then either `{k} ∪ X` is (up to `i₁, y'`) the complement of `{l} ∪ β_l`, or the side `X` of `k`
meets `β_l`, against the stability of `k` and `l`. -/
theorem A1_hard (hF : IsLoewyFamily F) (_hn : 6 ≤ Fintype.card m) (B : Finset m)
    (hB : ∀ i, i ∈ B ↔ Bad1 F i) (α β : m → Finset m) (hmin : ∀ i ∈ B, MinW F i (α i) (β i))
    {i₁ : m} (hi₁ : i₁ ∈ B) (hβ₁ : (β i₁).card = 2) (hge : ∀ i ∈ B, i ≠ i₁ → 3 ≤ (β i).card)
    (hle : ∀ i ∈ B, (β i₁).card ≤ (β i).card) (hr : 3 ≤ B.card) :
    2 * B.card + 3 ≤ Fintype.card m := by
  classical
  obtain ⟨x, y, hxy, hβxy⟩ := card_eq_two.1 hβ₁
  have hw₁ : Bad1W F i₁ (α i₁) {x, y} := hβxy ▸ (hmin i₁ hi₁).1
  have hxB : x ∉ B := fun h ↦ A1_i hF hxy hw₁ ((hB x).1 h)
  have hyB : y ∉ B := fun h ↦ A1_i hF hxy.symm (by rw [pair_comm]; exact hw₁) ((hB y).1 h)
  set I := B.erase i₁ with hIdef
  have hI : ∀ k ∈ I, k ∈ B ∧ k ≠ i₁ := fun k hk ↦ ⟨mem_of_mem_erase hk, ne_of_mem_erase hk⟩
  have h3I : ∀ k ∈ I, 3 ≤ (β k).card := fun k hk ↦ hge k (hI k hk).1 (hI k hk).2
  have hminI : ∀ k ∈ I, MinW F k (α k) (β k) := fun k hk ↦ hmin k (hI k hk).1
  have hstab := stable_family hF hminI h3I
  have hIcard : I.card + 1 = B.card := card_erase_add_one hi₁
  -- every `α k` has at least four elements
  have hα4 : ∀ k ∈ I, 4 ≤ (α k).card := by
    intro k hk
    obtain ⟨l, hl, hlk⟩ : ∃ l ∈ I, l ≠ k := by
      obtain ⟨a, ha, b, hb, hab⟩ := one_lt_card.1 (by omega : 1 < I.card)
      by_cases h : a = k
      · exact ⟨b, hb, fun e ↦ hab (h.trans e.symm)⟩
      · exact ⟨a, ha, h⟩
    rcases lt_or_ge (β l).card (β k).card with hlt | hle'
    · have := (hminI k hk).card_le
      have := h3I l hl
      omega
    have hlα := A7 hF (hminI k hk) (hminI l hl) (Ne.symm hlk) hle'
    have hpl := (hminI l hl).1.1
    obtain ⟨C, hC, hkC, hCl⟩ : ∃ C, IsSideOf α β l C ∧ k ∉ C ∧ (β l).card ≤ C.card := by
      rcases hpl.mem_or (Ne.symm hlk) with h | h
      · exact ⟨β l, .inr rfl, fun h' ↦ hpl.not_both h h', le_rfl⟩
      · exact ⟨α l, .inl rfl, fun h' ↦ hpl.not_both h' h, (hminI l hl).card_le⟩
    have hd := hstab k hk l hl (Ne.symm hlk) (β k) (.inr rfl)
      (fun h' ↦ (hminI k hk).1.1.not_both hlα h') C hC hkC
    have hsub : C ⊆ (α k).erase l := by
      intro w hw
      have hwl : w ≠ l := fun e ↦ (hminI l hl).notMem_side hC (e ▸ hw)
      have hwk : w ≠ k := fun e ↦ hkC (e ▸ hw)
      exact mem_erase.2 ⟨hwl, ((hminI k hk).1.1.mem_or hwk).resolve_right
        fun h' ↦ disjoint_left.1 hd h' hw⟩
    have := card_le_card hsub
    have := card_erase_add_one hlα
    have := h3I l hl
    omega
  -- at most one `j` with `i₁ ∈ β j` and `|β j| = 3`
  have huniq : ∀ j ∈ I, ∀ l ∈ I, i₁ ∈ β j → i₁ ∈ β l → (β j).card = 3 → (β l).card = 3 →
      j = l := by
    intro j hj l hl hj1 hl1 hj3 hl3
    by_contra hjl
    have hlα := A7 hF (hminI j hj) (hminI l hl) hjl (by omega)
    have hjα := A7 hF (hminI l hl) (hminI j hj) (Ne.symm hjl) (by omega)
    have hd := hstab j hj l hl hjl (β j) (.inr rfl)
      (fun h' ↦ (hminI j hj).1.1.not_both hlα h') (β l) (.inr rfl)
      (fun h' ↦ (hminI l hl).1.1.not_both hjα h')
    exact disjoint_left.1 hd hj1 hl1
  -- the element `y'` of `β₁` to delete
  have hchoice : ∃ x' y', x' ≠ y' ∧ β i₁ = {x', y'} ∧
      ∀ j ∈ I, i₁ ∈ β j → (β j).card = 3 → y' ∉ β j := by
    by_cases hj₀ : ∃ j₀ ∈ I, i₁ ∈ β j₀ ∧ (β j₀).card = 3
    · obtain ⟨j₀, hj₀, hi₁j₀, hj₀3⟩ := hj₀
      have hpj := (hminI j₀ hj₀).1.1
      rcases A8_ii hF (hmin i₁ hi₁) (hminI j₀ hj₀) (Ne.symm (hI j₀ hj₀).2) (hle j₀ (hI j₀ hj₀).1)
        hi₁j₀ with hd | ⟨-, h1, -⟩
      · exfalso
        have hxj : x ≠ j₀ := fun e ↦ hxB (e ▸ (hI j₀ hj₀).1)
        have hyj : y ≠ j₀ := fun e ↦ hyB (e ▸ (hI j₀ hj₀).1)
        have hx : x ∈ β j₀ := (hpj.mem_or hxj).resolve_left fun h ↦
          disjoint_left.1 hd (by rw [hβxy]; simp) h
        have hy : y ∈ β j₀ := (hpj.mem_or hyj).resolve_left fun h ↦
          disjoint_left.1 hd (by rw [hβxy]; simp) h
        have hix : i₁ ≠ x := fun e ↦ hw₁.1.notMem_right (by simp [e])
        have hiy : i₁ ≠ y := fun e ↦ hw₁.1.notMem_right (by simp [e])
        have heq : ({i₁, x, y} : Finset m) = β j₀ := eq_of_subset_of_card_le
          (by intro w hw; simp only [mem_insert, mem_singleton] at hw
              rcases hw with rfl | rfl | rfl <;> assumption)
          (by rw [hj₀3, card_insert_of_notMem (by simp [hix, hiy]), card_pair hxy])
        refine hF.false_of_compl hw₁.2.2 (hminI j₀ hj₀).1.2.1 (fun w ↦ ?_)
          (two_le_card_of_mem (a := x) (b := y) (by simp) (by simp) hxy)
          (le_trans hpj.2.2.1 (card_le_card (subset_insert _ _)))
        rw [heq, hpj.mem_right_iff, not_not]
      · obtain ⟨z, hz⟩ := card_pos.1 (by omega : 0 < (α j₀ ∩ β i₁).card)
        rw [mem_inter, hβxy, mem_insert, mem_singleton] at hz
        have hzβ : ∀ j ∈ I, i₁ ∈ β j → (β j).card = 3 → z ∉ β j := by
          intro j hj hj1 hj3 h'
          rw [huniq j hj j₀ hj₀ hj1 hi₁j₀ hj3 hj₀3] at h'
          exact hpj.not_both hz.1 h'
        rcases hz.2 with e | e
        · subst e
          exact ⟨y, z, hxy.symm, by rw [hβxy, pair_comm], hzβ⟩
        · subst e
          exact ⟨x, z, hxy, hβxy, hzβ⟩
    · push Not at hj₀
      exact ⟨x, y, hxy, hβxy, fun j hj hj1 hj3 ↦ absurd hj3 (hj₀ j hj hj1)⟩
  obtain ⟨x', y', hx'y', hβ', hy'β⟩ := hchoice
  have hpi₁ := (hmin i₁ hi₁).1.1
  have hx'B : x' ∉ B := by
    have : x' ∈ ({x, y} : Finset m) := by rw [← hβxy, hβ']; simp
    simp only [mem_insert, mem_singleton] at this
    rcases this with rfl | rfl <;> assumption
  have hy'B : y' ∉ B := by
    have : y' ∈ ({x, y} : Finset m) := by rw [← hβxy, hβ']; simp
    simp only [mem_insert, mem_singleton] at this
    rcases this with rfl | rfl <;> assumption
  have hix' : i₁ ≠ x' := fun e ↦ hpi₁.notMem_right (by rw [hβ', e]; simp)
  have hiy' : i₁ ≠ y' := fun e ↦ hpi₁.notMem_right (by rw [hβ', e]; simp)
  have hR₁ : F (insert i₁ {x', y'}) := hβ' ▸ (hmin i₁ hi₁).1.2.2
  have hL₁ : F (insert i₁ (α i₁)) := (hmin i₁ hi₁).1.2.1
  have hαi₁ : ∀ w, w ∈ α i₁ ↔ w ≠ i₁ ∧ w ≠ x' ∧ w ≠ y' := by
    intro w
    rw [hpi₁.iff_left, hβ']
    simp
  have hkI : ∀ k ∈ I, k ≠ i₁ ∧ k ≠ x' ∧ k ≠ y' := fun k hk ↦
    ⟨(hI k hk).2, fun e ↦ hx'B (e ▸ (hI k hk).1), fun e ↦ hy'B (e ▸ (hI k hk).1)⟩
  -- the reduced system on `S = N \ {i₁, y'}`
  set S := (univ.erase i₁).erase y' with hSdef
  set φ : m → Finset m := fun k ↦ ((α k).erase i₁).erase y' with hφ
  set ψ : m → Finset m := fun k ↦ ((β k).erase i₁).erase y' with hψ
  have hcardφ : ∀ k ∈ I, 2 ≤ (φ k).card := by
    intro k hk
    have h₁ := pred_card_le_card_erase (s := α k) (a := i₁)
    have h₂ := pred_card_le_card_erase (s := (α k).erase i₁) (a := y')
    have := hα4 k hk
    simp only [φ]
    omega
  have hcardψ : ∀ k ∈ I, 2 ≤ (ψ k).card := by
    intro k hk
    by_cases hi : i₁ ∈ β k
    · by_cases h3 : (β k).card = 3
      · have hy : y' ∉ (β k).erase i₁ := fun h ↦ hy'β k hk hi h3 (mem_of_mem_erase h)
        simp only [ψ, erase_eq_of_notMem hy]
        rw [card_erase_of_mem hi]
        omega
      · have h₁ := pred_card_le_card_erase (s := β k) (a := i₁)
        have h₂ := pred_card_le_card_erase (s := (β k).erase i₁) (a := y')
        have := h3I k hk
        simp only [ψ]
        omega
    · have h₂ := pred_card_le_card_erase (s := β k) (a := y')
      have := h3I k hk
      simp only [ψ, erase_eq_of_notMem hi]
      omega
  have hside : ∀ k X, IsSideOf φ ψ k X → ∃ X₀, IsSideOf α β k X₀ ∧ X = (X₀.erase i₁).erase y' := by
    rintro k X (rfl | rfl)
    · exact ⟨α k, .inl rfl, rfl⟩
    · exact ⟨β k, .inr rfl, rfl⟩
  have hFside : ∀ k ∈ I, ∀ X₀, IsSideOf α β k X₀ → F (insert k X₀) := by
    rintro k hk X₀ (rfl | rfl)
    · exact (hminI k hk).1.2.1
    · exact (hminI k hk).1.2.2
  have hcard₀ : ∀ k ∈ I, ∀ X₀, IsSideOf α β k X₀ → 2 ≤ X₀.card := by
    rintro k hk X₀ (rfl | rfl)
    · exact (hminI k hk).1.1.2.2.1
    · exact (hminI k hk).1.1.2.2.2
  have hcardred : ∀ k ∈ I, ∀ X₀, IsSideOf α β k X₀ → 2 ≤ ((X₀.erase i₁).erase y').card := by
    rintro k hk X₀ (rfl | rfl)
    · exact hcardφ k hk
    · exact hcardψ k hk
  -- hypothesis (iii), with `x'` in the first set
  have core : ∀ k ∈ I, ∀ l ∈ I, ∀ X₀, IsSideOf α β k X₀ → ∀ Y₀, IsSideOf α β l Y₀ →
      Disjoint (insert k ((X₀.erase i₁).erase y')) (insert l ((Y₀.erase i₁).erase y')) →
      insert k ((X₀.erase i₁).erase y') ∪ insert l ((Y₀.erase i₁).erase y') = S →
      x' ∈ insert k ((X₀.erase i₁).erase y') → False := by
    intro k hk l hl X₀ hX₀ Y₀ hY₀ hd hu hx'
    obtain ⟨hki, hkx, hky⟩ := hkI k hk
    obtain ⟨hli, hlx, hly⟩ := hkI l hl
    have hkX₀ : k ∉ X₀ := (hminI k hk).notMem_side hX₀
    have hlY₀ : l ∉ Y₀ := (hminI l hl).notMem_side hY₀
    have hu' : ∀ w, w ≠ i₁ → w ≠ y' → (w = k ∨ w ∈ X₀) ∨ (w = l ∨ w ∈ Y₀) := by
      intro w hwi hwy
      have : w ∈ S := by simp [S, hwi, hwy]
      rw [← hu] at this
      simp only [mem_union, mem_insert, mem_erase] at this
      tauto
    have hd' : ∀ w, (w = k ∨ (w ≠ y' ∧ w ≠ i₁ ∧ w ∈ X₀)) →
        ¬ (w = l ∨ (w ≠ y' ∧ w ≠ i₁ ∧ w ∈ Y₀)) := by
      intro w h1 h2
      exact disjoint_left.1 hd (by simpa using h1) (by simpa using h2)
    have hx'X₀ : x' ∈ X₀ := by
      simp only [mem_insert, mem_erase] at hx'
      rcases hx' with e | h
      · exact absurd e.symm hkx
      · exact h.2.2
    have hx'Y₀ : x' ∉ Y₀ := fun h ↦ hd' x' (.inr ⟨hx'y', hix'.symm, hx'X₀⟩)
      (.inr ⟨hx'y', hix'.symm, h⟩)
    have hlP : l ∉ insert k X₀ := by
      rw [mem_insert, not_or]
      have := hd' l
      refine ⟨fun e ↦ this (.inl e) (.inl rfl), fun h ↦ this (.inr ⟨hly, hli, h⟩) (.inl rfl)⟩
    have FP := hFside k hk X₀ hX₀
    have FQ := hFside l hl Y₀ hY₀
    by_cases hi₁Y : i₁ ∈ Y₀
    · -- Lemma A.8 for `i₁` and `l`
      have hpl := (hminI l hl).1.1
      rcases hY₀ with rfl | rfl
      · rcases A8_i hF (hmin i₁ hi₁) (hminI l hl) (Ne.symm hli) (hle l (hI l hl).1) hi₁Y with
          hdis | ⟨-, h2, -⟩
        · have : x' ∉ β l := fun h ↦ disjoint_left.1 hdis (by rw [hβ']; simp) h
          exact hx'Y₀ ((hpl.mem_or (fun e ↦ hlx e.symm)).resolve_right this)
        · have := h3I l hl; omega
      · rcases A8_ii hF (hmin i₁ hi₁) (hminI l hl) (Ne.symm hli) (hle l (hI l hl).1) hi₁Y with
          hdis | ⟨-, -, h1⟩
        · have : x' ∉ α l := fun h ↦ disjoint_left.1 hdis (by rw [hβ']; simp) h
          exact hx'Y₀ ((hpl.mem_or (fun e ↦ hlx e.symm)).resolve_left this)
        have hy'β : y' ∈ β l := by
          obtain ⟨z, hz⟩ := card_pos.1 (by omega : 0 < (β i₁ ∩ (β l).erase i₁).card)
          rw [mem_inter, hβ', mem_insert, mem_singleton, mem_erase] at hz
          rcases hz.1 with rfl | rfl
          · exact absurd hz.2.2 hx'Y₀
          · exact hz.2.2
        have hkα : k ∈ α l := by
          refine (hpl.mem_or (fun e ↦ ?_)).resolve_right fun h ↦ hd' k (.inl rfl)
            (.inr ⟨hky, hki, h⟩)
          exact hd' k (.inl rfl) (.inl e)
        have hkl : k ≠ l := fun e ↦ hpl.notMem_left (e ▸ hkα)
        by_cases hz : i₁ ∈ X₀ ∨ y' ∈ X₀
        · have hdis := hstab k hk l hl hkl X₀ hX₀ (fun h ↦ hlP (mem_insert_of_mem h)) (β l)
            (.inr rfl) (fun h ↦ hpl.not_both hkα h)
          rcases hz with hz | hz
          · exact disjoint_left.1 hdis hz hi₁Y
          · exact disjoint_left.1 hdis hz hy'β
        · push Not at hz
          refine hF.false_of_compl FP FQ (fun w ↦ ?_)
            ((hcard₀ k hk X₀ hX₀).trans (card_le_card (subset_insert _ _)))
            ((hcard₀ l hl (β l) (.inr rfl)).trans (card_le_card (subset_insert _ _)))
          have hkβ : k ∉ β l := fun h ↦ hpl.not_both hkα h
          simp only [mem_insert]
          constructor
          · rintro (rfl | hw) hP
            · exact hlP (by simpa using hP)
            by_cases hwi : w = i₁
            · subst hwi
              rcases hP with e | h
              · exact hki e.symm
              · exact hz.1 h
            by_cases hwy : w = y'
            · subst hwy
              rcases hP with e | h
              · exact hky e.symm
              · exact hz.2 h
            refine hd' w ?_ (.inr ⟨hwy, hwi, hw⟩)
            rcases hP with e | h
            · exact .inl e
            · exact .inr ⟨hwy, hwi, h⟩
          · intro hP
            by_cases hwi : w = i₁
            · exact .inr (hwi ▸ hi₁Y)
            by_cases hwy : w = y'
            · exact .inr (hwy ▸ hy'β)
            rcases hu' w hwi hwy with h | h
            · exact absurd h hP
            · exact h
    · -- closure with `{i₁} ∪ β₁` and `{i₁} ∪ α₁`
      have hP' := hF.ci FP hR₁ (a := x') (b := l) (mem_insert_of_mem hx'X₀) (by simp) hlP
        (by simp [hli, hlx, hly])
      have hlL : l ∈ insert i₁ (α i₁) := mem_insert_of_mem ((hαi₁ l).2 ⟨hli, hlx, hly⟩)
      have hx'L : x' ∉ insert i₁ (α i₁) := by
        rw [mem_insert, hαi₁]; simp [hix'.symm]
      have hQ' := hF.ri FQ hL₁ (a := l) (b := x') (mem_insert_self _ _) hlL
        (by rw [mem_insert, not_or]; exact ⟨hlx.symm, hx'Y₀⟩) hx'L
      -- a point of the reduced side `Y`
      obtain ⟨w₀, hw₀⟩ := card_pos.1 (by have := hcardred l hl Y₀ hY₀; omega :
        0 < ((Y₀.erase i₁).erase y').card)
      simp only [mem_erase] at hw₀
      have hw₀x : w₀ ≠ x' := fun e ↦ hx'Y₀ (e ▸ hw₀.2.2)
      have hw₀l : w₀ ≠ l := fun e ↦ hlY₀ (e ▸ hw₀.2.2)
      refine hF.false_of_compl hP' hQ' (fun w ↦ ?_)
        (two_le_card_of_mem (a := i₁) (b := x') (by simp) (by simp) hix')
        (two_le_card_of_mem (a := l) (b := w₀) (by simp [hlL])
          (mem_inter.2 ⟨mem_insert_of_mem hw₀.2.2,
            mem_insert_of_mem ((hαi₁ w₀).2 ⟨hw₀.2.1, hw₀x, hw₀.1⟩)⟩) (Ne.symm hw₀l))
      simp only [mem_insert, mem_inter, mem_union, mem_singleton]
      constructor
      · rintro ⟨hQ, hL⟩ hP
        rcases hL with e | hα
        · subst e
          rcases hQ with e | h
          · exact hli e.symm
          · exact hi₁Y h
        rw [hαi₁] at hα
        obtain ⟨hwi, hwx, hwy⟩ := hα
        have hP' : w = k ∨ w ∈ X₀ := by
          rcases hP with h | h
          · exact h
          · exfalso; rcases h with e | e | e
            · exact hwi e
            · exact hwx e
            · exact hwy e
        refine hd' w ?_ ?_
        · rcases hP' with e | h
          · exact .inl e
          · exact .inr ⟨hwy, hwi, h⟩
        · rcases hQ with e | h
          · exact .inl e
          · exact .inr ⟨hwy, hwi, h⟩
      · intro hP
        push Not at hP
        obtain ⟨⟨hwk, hwX⟩, hwi, hwx, hwy⟩ := hP
        refine ⟨?_, .inr ((hαi₁ w).2 ⟨hwi, hwx, hwy⟩)⟩
        rcases hu' w hwi hwy with h | h
        · rcases h with e | h
          · exact absurd e hwk
          · exact absurd h hwX
        · exact h
  have hsys : StableSystem S I φ ψ := by
    refine ⟨fun k hk ↦ ?_, fun k hk ↦ ?_, fun k hk ↦ ?_, hcardφ, hcardψ,
      fun k hk l hl hkl A hA hlA C hC hkC ↦ ?_, fun k hk l hl X hX Y hY hd hu ↦ ?_⟩
    · obtain ⟨hki, -, hky⟩ := hkI k hk
      simp [S, hki, hky]
    · exact disjoint_of_subset_left ((erase_subset _ _).trans (erase_subset _ _))
        (disjoint_of_subset_right ((erase_subset _ _).trans (erase_subset _ _))
          (hminI k hk).1.1.1)
    · have hc := (hminI k hk).1.1.2.1
      rw [compl_singleton] at hc
      simp only [φ, ψ, ← erase_union_distrib, hc, S]
      rw [erase_right_comm (s := univ) (a := k), erase_right_comm (s := univ.erase i₁) (a := k)]
    · obtain ⟨A₀, hA₀, rfl⟩ := hside k A hA
      obtain ⟨C₀, hC₀, rfl⟩ := hside l C hC
      obtain ⟨hli, -, hly⟩ := hkI l hl
      obtain ⟨hki, -, hky⟩ := hkI k hk
      have hd := hstab k hk l hl hkl A₀ hA₀
        (fun h ↦ hlA (mem_erase.2 ⟨hly, mem_erase.2 ⟨hli, h⟩⟩)) C₀ hC₀
        (fun h ↦ hkC (mem_erase.2 ⟨hky, mem_erase.2 ⟨hki, h⟩⟩))
      exact disjoint_of_subset_left ((erase_subset _ _).trans (erase_subset _ _))
        (disjoint_of_subset_right ((erase_subset _ _).trans (erase_subset _ _)) hd)
    · obtain ⟨X₀, hX₀, rfl⟩ := hside k X hX
      obtain ⟨Y₀, hY₀, rfl⟩ := hside l Y hY
      have hx'S : x' ∈ S := by simp [S, hix'.symm, hx'y']
      rw [← hu] at hx'S
      rcases mem_union.1 hx'S with h | h
      · exact core k hk l hl X₀ hX₀ Y₀ hY₀ hd hu h
      · exact core l hl k hk Y₀ hY₀ X₀ hX₀ hd.symm (by rw [union_comm]; exact hu) h
  have hA9 := A9 (I.card - 1) S I φ ψ (by omega) hsys
  have hS1 := card_erase_add_one (mem_univ i₁)
  have hS2 := card_erase_add_one (mem_erase.2 ⟨Ne.symm hiy', mem_univ y'⟩ :
    y' ∈ (univ : Finset m).erase i₁)
  rw [card_univ] at hS1
  rw [← hSdef] at hS2
  omega

open Classical in
/-- **Theorem A.1, (a.4).** `|𝓑₁ ∪ 𝓑₂| ≤ n - 3` or `n ≥ 2 |𝓑₁| + 3`. -/
theorem A1_key (hF : IsLoewyFamily F) (hn : 5 ≤ Fintype.card m) :
    (univ.filter fun i ↦ Bad1 F i ∨ Bad2 F i).card ≤ Fintype.card m - 3 ∨
      2 * (univ.filter fun i ↦ Bad1 F i).card + 3 ≤ Fintype.card m := by
  set B := univ.filter fun i ↦ Bad1 F i with hBdef
  have hB : ∀ i, i ∈ B ↔ Bad1 F i := by simp [B]
  by_cases hr : B.card ≤ 1
  · right; omega
  push Not at hr
  rcases (show Fintype.card m = 5 ∨ 6 ≤ Fintype.card m by omega) with h5 | hn6
  · exfalso
    obtain ⟨i, hi, j, hj, hij⟩ := one_lt_card.1 hr
    exact bad1_n5 hF h5 hij ((hB i).1 hi) ((hB j).1 hj)
  -- minimal witnesses
  have hex : ∀ i ∈ B, ∃ p : Finset m × Finset m, MinW F i p.1 p.2 := fun i hi ↦ by
    obtain ⟨a, b, h⟩ := exists_minW ((hB i).1 hi)
    exact ⟨(a, b), h⟩
  choose! W hW using hex
  set α : m → Finset m := fun i ↦ (W i).1 with hα
  set β : m → Finset m := fun i ↦ (W i).2 with hβ
  have hmin : ∀ i ∈ B, MinW F i (α i) (β i) := hW
  obtain ⟨i₁, hi₁, hi₁min⟩ := B.exists_min_image (fun i ↦ (β i).card) (card_pos.1 (by omega))
  by_cases h3 : 3 ≤ (β i₁).card
  · -- all minimal sides have at least three elements: Lemma A.9
    right
    have hsys : StableSystem univ B α β := by
      refine ⟨subset_univ _, fun k hk ↦ (hmin k hk).1.1.1, fun k hk ↦ ?_,
        fun k hk ↦ (hmin k hk).1.1.2.2.1, fun k hk ↦ (hmin k hk).1.1.2.2.2,
        fun k hk l hl hkl A hA hlA C hC hkC ↦ ?_, fun k hk l hl X hX Y hY hd hu ↦ ?_⟩
      · rw [(hmin k hk).1.1.2.1, compl_singleton]
      · have key : ∀ k ∈ B, ∀ l ∈ B, k ≠ l → (β k).card ≤ (β l).card → ∀ A,
            IsSideOf α β k A → l ∉ A → ∀ C, IsSideOf α β l C → k ∉ C → Disjoint A C := by
          intro k hk l hl hkl hle A hA hlA C hC hkC
          have := stable_of_three hF (hmin k hk) (hmin l hl) hkl hle
            ((h3.trans (hi₁min k hk))) A (by simpa [IsSideOf] using hA) hlA C
            (by simpa [IsSideOf, hkl.symm] using hC) hkC
          exact this
        rcases le_total (β k).card (β l).card with hle | hle
        · exact key k hk l hl hkl hle A hA hlA C hC hkC
        · exact (key l hl k hk hkl.symm hle C hC hkC A hA hlA).symm
      · have hFX : F (insert k X) := by
          rcases hX with rfl | rfl
          · exact (hmin k hk).1.2.1
          · exact (hmin k hk).1.2.2
        have hFY : F (insert l Y) := by
          rcases hY with rfl | rfl
          · exact (hmin l hl).1.2.1
          · exact (hmin l hl).1.2.2
        have hX2 : 2 ≤ X.card := by
          rcases hX with rfl | rfl
          · exact (hmin k hk).1.1.2.2.1
          · exact (hmin k hk).1.1.2.2.2
        have hY2 : 2 ≤ Y.card := by
          rcases hY with rfl | rfl
          · exact (hmin l hl).1.1.2.2.1
          · exact (hmin l hl).1.1.2.2.2
        refine hF.false_of_compl hFX hFY (fun w ↦ ⟨fun hw hw' ↦ disjoint_left.1 hd hw' hw,
          fun hw ↦ ?_⟩) (hX2.trans (card_le_card (subset_insert _ _)))
          (hY2.trans (card_le_card (subset_insert _ _)))
        have : w ∈ insert k X ∪ insert l Y := by rw [hu]; exact mem_univ w
        exact (mem_union.1 this).resolve_left hw
    have := A9 (B.card - 1) univ B α β (by omega) hsys
    rwa [card_univ] at this
  have h2 : (β i₁).card = 2 := le_antisymm (by omega) (hmin i₁ hi₁).1.1.2.2.2
  by_cases hex2 : ∃ i₂ ∈ B, i₂ ≠ i₁ ∧ (β i₂).card = 2
  · -- two two-element sides: Lemmas A.4, A.5
    left
    obtain ⟨i₂, hi₂, hne, h22⟩ := hex2
    obtain ⟨x, y, hxy, hβ1⟩ := card_eq_two.1 h2
    obtain ⟨u, v, huv, hβ2⟩ := card_eq_two.1 h22
    have w1 : Bad1W F i₁ (α i₁) {x, y} := hβ1 ▸ (hmin i₁ hi₁).1
    have w2 : Bad1W F i₂ (α i₂) {u, v} := hβ2 ▸ (hmin i₂ hi₂).1
    exact two_sides_bound hF hn6 hne.symm hxy huv w1 w2
  push Not at hex2
  right
  have hge : ∀ i ∈ B, i ≠ i₁ → 3 ≤ (β i).card := fun i hi hne ↦ by
    have := hex2 i hi hne
    have := (hmin i hi).1.1.2.2.2
    omega
  by_cases hr2 : B.card = 2
  · obtain ⟨i₂, hi₂, hne⟩ : ∃ i₂ ∈ B, i₂ ≠ i₁ := by
      obtain ⟨a, ha, b, hb, hab⟩ := one_lt_card.1 hr
      by_cases h : a = i₁
      · exact ⟨b, hb, fun e ↦ hab (h.trans e.symm)⟩
      · exact ⟨a, ha, h⟩
    have := (hmin i₂ hi₂).card_le
    have := hge i₂ hi₂ hne
    have := (hmin i₂ hi₂).1.1.card_add
    omega
  · exact A1_hard hF hn6 B hB α β hmin hi₁ h2 hge hi₁min (by omega)

open Classical in
/-- **Loewy, Theorem A.1**, for an abstract family: at most `n - 3` bad indices if `n ≥ 5`. -/
theorem card_bad_le_family (hF : IsLoewyFamily F) (hn : 5 ≤ Fintype.card m) :
    (univ.filter fun i ↦ Bad1 F i ∨ Bad2 F i).card ≤ Fintype.card m - 3 := by
  have K1 := A1_key hF hn
  have K2 := A1_key hF.compl hn
  simp only [bad1_complFam_iff, bad2_complFam_iff] at K2
  have heq : (univ.filter fun i ↦ Bad2 F i ∨ Bad1 F i) =
      univ.filter fun i ↦ Bad1 F i ∨ Bad2 F i := by
    ext; simp [or_comm]
  rw [heq] at K2
  rcases K1 with h | h
  · exact h
  rcases K2 with h' | h'
  · exact h'
  have := card_union_le (univ.filter fun i ↦ Bad1 F i) (univ.filter fun i ↦ Bad2 F i)
  rw [← filter_or] at this
  omega

end Loewy

end Matrix
