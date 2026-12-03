/-
Copyright (c) 2026 University of Washington Math AI Lab. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import DetPoly.Loewy.Family

/-!
# Loewy's Appendix, Lemmas A.1–A.5: bad indices with a two-element side
-/

@[expose] public section

namespace Matrix

namespace Loewy

open Finset

variable {m : Type*} [Fintype m] [DecidableEq m] {F : Finset m → Prop}

/-- **Lemma A.1(i)**, with `v` on the `α` side of `u`. -/
theorem A1_i_aux (hF : IsLoewyFamily F) {i u v : m} {α αu βu : Finset m}
    (h : Bad1W F i α {u, v}) (hu : Bad1W F u αu βu) (hv : v ∈ αu) : False := by
  obtain ⟨hp, hL, hR⟩ := h
  obtain ⟨hpu, hLu, hRu⟩ := hu
  have hiu : i ≠ u := fun e ↦ hp.notMem_right (by simp [e])
  have hiv : i ≠ v := fun e ↦ hp.notMem_right (by simp [e])
  have hvu : v ≠ u := fun e ↦ hpu.notMem_left (e ▸ hv)
  have hβu₀ := hpu.notMem_right
  have hv' := hv
  rw [hpu.iff_left] at hv'
  rcases hpu.mem_or hiu with hi | hi
  · -- `i ∈ αu`, so `βu ⊆ α`: r.i. `{i} ∪ α` and `{u} ∪ βu`
    rw [hpu.iff_left] at hi
    obtain ⟨a, ha⟩ := card_pos.1 (by have := hpu.2.2.2; omega : 0 < βu.card)
    have haα : a ∈ α := by
      rw [hp.iff_left]
      simp only [mem_insert, mem_singleton, not_or]
      refine ⟨fun e ↦ hi.2 (e ▸ ha), fun e ↦ hβu₀ (e ▸ ha), fun e ↦ hv'.2 (e ▸ ha)⟩
    have hX := hF.ri hL hRu (a := a) (b := v) (mem_insert_of_mem haα)
      (mem_insert_of_mem ha) (by simp [hiv.symm, hp.iff_left]) (by simp [hvu, hv'.2])
    refine hF.false_of_compl hX hLu (fun x ↦ ?_) ?_
      (le_trans hpu.2.2.1 (card_le_card (subset_insert _ _)))
    · simp only [mem_insert, mem_inter, mem_singleton, hp.iff_left, hpu.iff_left] at hi hv' ⊢
      grind
    · refine le_trans hpu.2.2.2 (card_le_card fun x hx ↦ ?_)
      have hxα : x ∈ α := by
        rw [hp.iff_left]
        simp only [mem_insert, mem_singleton, not_or]
        refine ⟨fun e ↦ hi.2 (e ▸ hx), fun e ↦ hβu₀ (e ▸ hx), fun e ↦ hv'.2 (e ▸ hx)⟩
      exact mem_inter.2 ⟨mem_insert_of_mem hxα, mem_insert_of_mem hx⟩
  · -- `i ∈ βu`: r.i. `{u} ∪ αu` and `{i, u, v}`
    obtain ⟨b, hb, hbi⟩ : ∃ b ∈ βu, b ≠ i := by
      by_contra! hc
      have : βu.card ≤ 1 := card_le_one.2 fun a ha b hb ↦ (hc a ha).trans (hc b hb).symm
      have := hpu.2.2.2
      omega
    have hX := hF.ri hLu hR (a := u) (b := b) (mem_insert_self _ _) (by simp)
      (by simp only [mem_insert, hpu.iff_left, not_or]; exact ⟨fun e ↦ hβu₀ (e ▸ hb),
        fun h ↦ h.2 hb⟩)
      (by simp only [mem_insert, mem_singleton, not_or]
          exact ⟨hbi, fun e ↦ hβu₀ (e ▸ hb), fun e ↦ hv'.2 (e ▸ hb)⟩)
    refine hF.false_of_compl hX hL (fun x ↦ ?_)
      (two_le_card_of_mem (a := u) (b := v) (by simp) (by simp [hv]) hvu.symm)
      (le_trans hp.2.2.1 (card_le_card (subset_insert _ _)))
    simp only [mem_insert, mem_inter, mem_singleton, hp.iff_left, hpu.iff_left] at hi hv' ⊢
    grind

/-- **Lemma A.1(i).** If `i ∈ 𝓑₁` with the two-element side `{u, v}`, then `u ∉ 𝓑₁`. -/
theorem A1_i (hF : IsLoewyFamily F) {i u v : m} {α : Finset m} (huv : u ≠ v)
    (h : Bad1W F i α {u, v}) : ¬ Bad1 F u := by
  rintro ⟨αu, βu, hu⟩
  rcases hu.1.mem_or huv.symm with hv | hv
  · exact A1_i_aux hF h hu hv
  · exact A1_i_aux hF h hu.symm hv

/-- **Lemma A.1(ii)**, the shape of the type-2 witness. If `i ∈ 𝓑₁` with the two-element side
`{u, v}` and `v ∈ 𝓑₂` with `u ∈ αv`, then `αv = {u, w}` with `w ∈ α`. -/
theorem A1_ii_aux (hF : IsLoewyFamily F) {i u v : m} {α αv βv : Finset m}
    (h : Bad1W F i α {u, v}) (hv2 : Bad2W F v αv βv) (hu : u ∈ αv) :
    ∃ w ∈ α, αv = {u, w} := by
  obtain ⟨hp, hL, hR⟩ := h
  obtain ⟨hpv, hLv, hRv⟩ := hv2
  have hiu : i ≠ u := fun e ↦ hp.notMem_right (by simp [e])
  have hiv : i ≠ v := fun e ↦ hp.notMem_right (by simp [e])
  have huv : u ≠ v := fun e ↦ hpv.notMem_left (e ▸ hu)
  have hu' := hu
  rw [hpv.iff_left] at hu'
  have hvβ := hpv.notMem_right
  rcases hpv.mem_or hiv with hi | hi
  · -- `i ∈ αv`: c.i. `{i, u, v}` and `αv`, against `βv`
    exfalso
    have hi' := hi
    rw [hpv.iff_left] at hi'
    obtain ⟨b, hb⟩ := card_pos.1 (by have := hpv.2.2.2; omega : 0 < βv.card)
    have hX := hF.ci hR hLv (a := u) (b := b) (by simp) hu
      (by simp only [mem_insert, mem_singleton, not_or]
          exact ⟨fun e ↦ hi'.2 (e ▸ hb), fun e ↦ hu'.2 (e ▸ hb), fun e ↦ hvβ (e ▸ hb)⟩)
      (by rw [hpv.iff_left]; simp [hb])
    refine hF.false_of_compl hX hRv (fun x ↦ ?_)
      (two_le_card_of_mem (a := u) (b := v) (by simp) (by simp) huv) hpv.2.2.2
    simp only [mem_insert, mem_union, mem_singleton, hpv.iff_left] at hi' hu' ⊢
    grind
  · -- `i ∈ βv`: `|αv| = 2`
    have hle : αv.card ≤ 2 := by
      by_contra hc
      have : 2 ≤ (αv.erase u).card := by rw [card_erase_of_mem hu]; omega
      obtain ⟨w₁, hw₁, w₂, hw₂, hw⟩ := one_lt_card.1 this
      rw [mem_erase] at hw₁ hw₂
      have hw₁' := hw₁.2
      rw [hpv.iff_left] at hw₁'
      have hw₁α : w₁ ∈ α := by
        rw [hp.iff_left]
        simp only [mem_insert, mem_singleton, not_or]
        exact ⟨fun e ↦ hw₁'.2 (e ▸ hi), hw₁.1, hw₁'.1⟩
      have hX₁ := hF.ci hR hRv (a := i) (b := w₁) (mem_insert_self _ _) hi
        (by simp only [mem_insert, mem_singleton, not_or]
            exact ⟨fun e ↦ hw₁'.2 (e ▸ hi), hw₁.1, hw₁'.1⟩) hw₁'.2
      have hX₂ := hF.ri hL hLv (a := w₁) (b := v) (mem_insert_of_mem hw₁α) hw₁.2
        (by simp [hiv.symm, hp.iff_left]) hpv.notMem_left
      refine hF.false_of_compl hX₂ hX₁ (fun x ↦ ?_)
        (two_le_card_of_mem (a := w₁) (b := w₂) (mem_inter.2 ⟨mem_insert_of_mem hw₁α, hw₁.2⟩)
          ?_ hw) (two_le_card_of_mem (a := i) (b := u) (by simp) (by simp) hiu)
      · simp only [mem_insert, mem_union, mem_inter, mem_singleton, hp.iff_left,
          hpv.iff_left] at hi hu' ⊢
        grind
      · have hw₂' := hw₂.2
        rw [hpv.iff_left] at hw₂'
        refine mem_inter.2 ⟨mem_insert_of_mem ?_, hw₂.2⟩
        rw [hp.iff_left]
        simp only [mem_insert, mem_singleton, not_or]
        exact ⟨fun e ↦ hw₂'.2 (e ▸ hi), hw₂.1, hw₂'.1⟩
    obtain ⟨p, q, hpq, hαv⟩ := card_eq_two.1 (le_antisymm hle hpv.2.2.1)
    have key : ∀ w, w ∈ αv → w ≠ u → w ∈ α := by
      intro w hw hwu
      have hw' := hw
      rw [hpv.iff_left] at hw'
      rw [hp.iff_left]
      simp only [mem_insert, mem_singleton, not_or]
      exact ⟨fun e ↦ hw'.2 (e ▸ hi), hwu, hw'.1⟩
    rw [hαv] at hu
    rcases mem_insert.1 hu with rfl | hu
    · exact ⟨q, key q (by simp [hαv]) hpq.symm, hαv⟩
    · rw [mem_singleton] at hu
      subst hu
      exact ⟨p, key p (by simp [hαv]) hpq, by rw [hαv, pair_comm]⟩

/-- **Lemma A.1(ii).** If `i ∈ 𝓑₁` with the two-element side `{u, v}`, then `u` and `v` are not
both in `𝓑₂`. (Loewy also records the shape of the witness: `A1_ii_aux`.) -/
theorem A1_ii (hF : IsLoewyFamily F) {i u v : m} {α : Finset m} (huv : u ≠ v)
    (h : Bad1W F i α {u, v}) : ¬ (Bad2 F u ∧ Bad2 F v) := by
  rintro ⟨hu2, αv, βv, hv2⟩
  have hiu : u ∉ α := fun hu ↦ h.1.not_both hu (by simp)
  have main {αv βv : Finset m} (hv2 : Bad2W F v αv βv) (hu : u ∈ αv) : False := by
    obtain ⟨w, hw, rfl⟩ := A1_ii_aux hF h hv2 hu
    have hw' : u ≠ w := fun e ↦ hiu (e ▸ hw)
    have := A1_i hF.compl hw' (bad2W_iff_bad1W_complFam.1 hv2).symm
    exact this (bad2_iff_bad1_complFam.1 hu2)
  rcases hv2.1.mem_or huv with hu | hu
  · exact main hv2 hu
  · exact main hv2.symm hu

omit [DecidableEq m] in
/-- An element outside five given ones, when `n ≥ 6`. -/
theorem exists_notMem_five (hn : 6 ≤ Fintype.card m) (a b c d e : m) :
    ∃ x, x ≠ a ∧ x ≠ b ∧ x ≠ c ∧ x ≠ d ∧ x ≠ e := by
  classical
  have h5 : ({a, b, c, d, e} : Finset m).card < (univ : Finset m).card := by
    rw [card_univ]
    refine lt_of_le_of_lt ?_ (by omega : 5 < Fintype.card m)
    refine (card_insert_le _ _).trans (Nat.succ_le_succ ((card_insert_le _ _).trans
      (Nat.succ_le_succ ((card_insert_le _ _).trans (Nat.succ_le_succ ?_)))))
    exact (card_insert_le _ _).trans (by simp)
  obtain ⟨x, -, hx⟩ := exists_mem_notMem_of_card_lt_card h5
  simp only [mem_insert, mem_singleton, not_or] at hx
  exact ⟨x, hx⟩

/-- Facts about two type-1 bad indices whose two-element sides `{x, y}`, `{y, z}` overlap: the
indices `i, j` are not among `x, y, z`. -/
theorem A2_setup (hF : IsLoewyFamily F) {i j x y z : m} {αi αj : Finset m} (hxy : x ≠ y)
    (hyz : y ≠ z) (hi : Bad1W F i αi {x, y}) (hj : Bad1W F j αj {y, z}) :
    i ≠ x ∧ i ≠ y ∧ i ≠ z ∧ j ≠ x ∧ j ≠ y ∧ j ≠ z := by
  have hix : i ≠ x := fun e ↦ hi.1.notMem_right (by simp [e])
  have hiy : i ≠ y := fun e ↦ hi.1.notMem_right (by simp [e])
  have hjy : j ≠ y := fun e ↦ hj.1.notMem_right (by simp [e])
  have hjz : j ≠ z := fun e ↦ hj.1.notMem_right (by simp [e])
  have hiz : i ≠ z := by
    rintro rfl
    exact A1_i hF hyz.symm (by rw [pair_comm]; exact hj) ⟨_, _, hi⟩
  have hjx : j ≠ x := by
    rintro rfl
    exact A1_i hF hxy hi ⟨_, _, hj⟩
  exact ⟨hix, hiy, hiz, hjx, hjy, hjz⟩

/-- **Lemma A.2.** Let `i ≠ j` be in `𝓑₁` with two-element sides `{x, y}` and `{y, z}`
(`x, y, z` distinct). If `n ≥ 6`, then `y ∉ 𝓑₁ ∪ 𝓑₂`. -/
theorem A2 (hF : IsLoewyFamily F) (hn : 6 ≤ Fintype.card m) {i j x y z : m} {αi αj : Finset m}
    (hij : i ≠ j) (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) (hi : Bad1W F i αi {x, y})
    (hj : Bad1W F j αj {y, z}) : ¬ Bad1 F y ∧ ¬ Bad2 F y := by
  obtain ⟨hix, hiy, hiz, hjx, hjy, hjz⟩ := A2_setup hF hxy hyz hi hj
  refine ⟨A1_i hF hxy.symm (by rw [pair_comm]; exact hi), ?_⟩
  rintro ⟨αy, βy, hy⟩
  -- the main case: `αy = {x, z}`
  have main {αy βy : Finset m} (hy : Bad2W F y αy βy) (hαy : αy = {x, z}) : False := by
    subst hαy
    obtain ⟨hpy, hLy, hRy⟩ := hy
    obtain ⟨b, hbi, hbj, hbx, hby, hbz⟩ := exists_notMem_five hn i j x y z
    have h₁ := hF.ci hi.2.2 hLy (a := x) (b := j) (by simp) (by simp) (by simp [hij.symm, hjx, hjy])
      (by simp [hjx, hjz])
    have h₂ := hF.ci hj.2.2 hLy (a := z) (b := i) (by simp) (by simp) (by simp [hij, hiy, hiz])
      (by simp [hix, hiz])
    have h₃ := hF.ri h₁ h₂ (a := x) (b := b) (by simp) (by simp)
      (by simp [hbi, hbx, hby, hbz]) (by simp [hbj, hbx, hby, hbz])
    refine hF.false_of_compl h₃ hRy (fun w ↦ ?_)
      (two_le_card_of_mem (a := x) (b := y) (by simp) (by simp) hxy) hpy.2.2.2
    rw [hpy.mem_right_iff]
    simp only [mem_insert, mem_union, mem_inter, mem_singleton]
    grind
  have hx : ∀ {αv βv : Finset m}, Bad2W F y αv βv → x ∈ αv → ∃ w ∈ αi, αv = {x, w} :=
    fun hv hu ↦ A1_ii_aux hF hi hv hu
  have hz : ∀ {αv βv : Finset m}, Bad2W F y αv βv → z ∈ αv → ∃ w ∈ αj, αv = {z, w} :=
    fun hv hu ↦ A1_ii_aux hF (by rw [pair_comm] at hj; exact hj) hv hu
  have hcard := hy.1.card_add
  rcases hy.1.mem_or hxy with hxα | hxβ <;> rcases hy.1.mem_or hyz.symm with hzα | hzβ
  · obtain ⟨w, -, hw⟩ := hx hy hxα
    have : z ∈ ({x, w} : Finset m) := hw ▸ hzα
    simp only [mem_insert, mem_singleton] at this
    rcases this with e | rfl
    · exact hxz e.symm
    · exact main hy hw
  · obtain ⟨w, -, hw⟩ := hx hy hxα
    obtain ⟨w', -, hw'⟩ := hz hy.symm hzβ
    have h1 : αy.card ≤ 2 := hw ▸ card_le_two
    have h2 : βy.card ≤ 2 := hw' ▸ card_le_two
    omega
  · obtain ⟨w, -, hw⟩ := hx hy.symm hxβ
    obtain ⟨w', -, hw'⟩ := hz hy hzα
    have h1 : βy.card ≤ 2 := hw ▸ card_le_two
    have h2 : αy.card ≤ 2 := hw' ▸ card_le_two
    omega
  · obtain ⟨w, -, hw⟩ := hx hy.symm hxβ
    have : z ∈ ({x, w} : Finset m) := hw ▸ hzβ
    simp only [mem_insert, mem_singleton] at this
    rcases this with e | rfl
    · exact hxz e.symm
    · exact main hy.symm hw

/-- **Lemma A.3**, main case: `αx = {y, a}`, `αz = {y, b}`. -/
theorem A3_main (hF : IsLoewyFamily F) {i j x y z a b : m} {αi αj βx βz : Finset m}
    (hij : i ≠ j) (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) (hi : Bad1W F i αi {x, y})
    (hj : Bad1W F j αj {y, z}) (hx : Bad2W F x {y, a} βx) (ha : a ∈ αi)
    (hz : Bad2W F z {y, b} βz) (hb : b ∈ αj) : False := by
  obtain ⟨hix, hiy, hiz, hjx, hjy, hjz⟩ := A2_setup hF hxy hyz hi hj
  obtain ⟨hpi, hLi, hRi⟩ := hi
  obtain ⟨hpj, hLj, hRj⟩ := hj
  obtain ⟨hpx, hRx, hLx⟩ := hx
  obtain ⟨hpz, hRz, hLz⟩ := hz
  have hay : a ≠ y := by
    rintro rfl
    have := hpx.2.2.1
    simp at this
  have hby : b ≠ y := by
    rintro rfl
    have := hpz.2.2.1
    simp at this
  have hax : a ≠ x := fun e ↦ hpx.notMem_left (by simp [e])
  have hbz : b ≠ z := fun e ↦ hpz.notMem_left (by simp [e])
  rw [hpi.iff_left] at ha
  rw [hpj.iff_left] at hb
  simp only [mem_insert, mem_singleton, not_or] at ha hb
  have hβx := hpx.mem_right_iff
  have hβz := hpz.mem_right_iff
  have hαi := hpi.iff_left
  have hαj := hpj.iff_left
  -- `a ≠ z`
  have haz : a ≠ z := by
    rintro rfl
    refine hF.false_of_compl hRx hLj (fun w ↦ ?_)
      (two_le_card_of_mem (a := y) (b := a) (by simp) (by simp) hay.symm)
      (le_trans hpj.2.2.1 (card_le_card (subset_insert _ _)))
    simp only [mem_insert, mem_singleton, hαj]
    grind
  -- `b ≠ x`
  have hbx : b ≠ x := by
    rintro rfl
    refine hF.false_of_compl hRz hLi (fun w ↦ ?_)
      (two_le_card_of_mem (a := y) (b := b) (by simp) (by simp) hby.symm)
      (le_trans hpi.2.2.1 (card_le_card (subset_insert _ _)))
    simp only [mem_insert, mem_singleton, hαi]
    grind
  -- `a ≠ j`
  have haj : a ≠ j := by
    rintro rfl
    have h₁ := hF.ri hLj hLx (a := i) (b := y) (by simp [hαj, hij, hiy, hiz])
      (by rw [hβx]; simp [hix, hiy, hij]) (by simp [hαj, hjy.symm]) (by rw [hβx]; simp)
    have h₂ := hF.ci h₁ hRi (a := i) (b := a) (by rw [mem_inter, hβx]; simp [hαj, hij, hiy, hiz,
      hix]) (by simp) (by simp [hβx]) (by simp [hij.symm, hjx, hjy])
    have h₃ := hF.ri hLi hRj (a := a) (b := x) (by simp [hαi, hij.symm, hjx, hjy])
      (by simp) (by simp [hαi, hix.symm]) (by simp [hjx.symm, hxy, hxz])
    refine hF.false_of_compl h₂ h₃ (fun w ↦ ?_)
      (two_le_card_of_mem (a := i) (b := x) (by simp) (by simp) hix)
      (two_le_card_of_mem (a := a) (b := z) (by simp [hαi, hij.symm, hjx, hjy, hjz])
        (by simp [hαi, hiz.symm, hxz.symm, hyz.symm]) hjz)
    simp only [mem_insert, mem_inter, mem_union, mem_singleton, hαi, hαj, hβx]
    grind
  -- `b ≠ i`
  have hbi : b ≠ i := by
    rintro rfl
    have h₁ := hF.ri hLi hLz (a := j) (b := y) (by simp [hαi, hij.symm, hjx, hjy])
      (by rw [hβz]; simp [hjz, hjy, hij.symm]) (by simp [hαi, hiy.symm])
      (by rw [hβz]; simp)
    have h₂ := hF.ci h₁ hRj (a := j) (b := b) (by rw [mem_inter, hβz]; simp [hαi, hij.symm,
      hjy, hjx, hjz]) (by simp) (by simp [hβz]) (by simp [hij, hiy, hiz])
    have h₃ := hF.ri hRi hLj (a := b) (b := z) (by simp)
      (by simp [hαj, hij, hiy, hiz]) (by simp [hiz.symm, hxz.symm, hyz.symm])
      (by simp [hαj, hjz.symm])
    refine hF.false_of_compl h₂ h₃ (fun w ↦ ?_)
      (two_le_card_of_mem (a := j) (b := z) (by simp) (by simp) hjz)
      (two_le_card_of_mem (a := b) (b := x) (by simp [hαj, hb.1, hb.2.1, hb.2.2])
        (by simp [hαj, hjx.symm, hxy, hxz]) hbx)
    simp only [mem_insert, mem_inter, mem_union, mem_singleton, hαi, hαj, hβz]
    grind
  -- `a ≠ b`
  have hab : a ≠ b := by
    rintro rfl
    have h₁ := hF.ci hLx hLz (a := i) (b := y) (by rw [hβx]; simp [hix, hiy, ha.1.symm])
      (by rw [hβz]; simp [hiz, hiy, ha.1.symm]) (by rw [hβx]; simp) (by rw [hβz]; simp)
    refine hF.false_of_compl hRx h₁ (fun w ↦ ?_)
      (two_le_card_of_mem (a := y) (b := a) (by simp) (by simp) hay.symm)
      (two_le_card_of_mem (a := i) (b := j) (by rw [mem_union, hβx]; simp [hix, hiy, ha.1.symm])
        (by rw [mem_union, hβx]; simp [hjx, hjy, haj.symm]) hij)
    simp only [mem_insert, mem_union, mem_singleton, hβx, hβz]
    grind
  -- the final contradiction: `F {a, b}` and `F (N \ {a, b})`
  have k₁ := hF.ci hRx hRz (a := y) (b := i) (by simp) (by simp) (by simp [hiy, ha.1.symm])
    (by simp [hiy, hbi.symm])
  have k₂ := hF.ri k₁ hLi (a := a) (b := x) (by simp) (by simp [hαi, ha.1, ha.2.1, ha.2.2])
    (by simp [hxy, hax.symm, hbx.symm]) (by simp [hαi, hix.symm])
  have k₃ := hF.ri hLx hLz (a := i) (b := y) (by rw [hβx]; simp [hix, hiy, ha.1.symm])
    (by rw [hβz]; simp [hiz, hiy, hbi.symm]) (by rw [hβx]; simp) (by rw [hβz]; simp)
  have k₄ := hF.ci k₃ hRi (a := i) (b := z) (by rw [mem_inter, hβx, hβz]; simp [hix, hiy, hiz,
    ha.1.symm, hbi.symm]) (by simp) (by rw [mem_inter, hβz]; simp) (by simp [hiz.symm, hxz.symm,
    hyz.symm])
  have k₅ := hF.ci k₄ hRj (a := j) (b := a) (by rw [mem_union, mem_inter, hβx, hβz]; simp [hjx,
    hjy, hjz, haj.symm, hb.1.symm]) (by simp) (by rw [mem_union, mem_inter, hβx]; simp [hax,
    hay, ha.1]) (by simp [haj, hay, haz])
  refine hF.false_of_compl k₂ k₅ (fun w ↦ ?_)
    (two_le_card_of_mem (a := a) (b := b) (by simp [hαi, ha.1, ha.2.1, ha.2.2])
      (by simp [hαi, hbi, hbx, hby]) hab)
    (two_le_card_of_mem (a := i) (b := j) (by simp) (by simp) hij)
  simp only [mem_insert, mem_inter, mem_union, mem_singleton, hαi, hβx, hβz]
  grind

/-- **Lemma A.3.** Under the hypotheses of Lemma A.2, `x` and `z` are not both bad. (By
Lemma A.1(i) neither is in `𝓑₁`; here we show they are not both in `𝓑₂`.) -/
theorem A3 (hF : IsLoewyFamily F) {i j x y z : m} {αi αj : Finset m} (hij : i ≠ j)
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) (hi : Bad1W F i αi {x, y})
    (hj : Bad1W F j αj {y, z}) : ¬ (Bad2 F x ∧ Bad2 F z) := by
  rintro ⟨⟨αx, βx, hx⟩, ⟨αz, βz, hz⟩⟩
  have hi' : Bad1W F i αi {y, x} := by rw [pair_comm]; exact hi
  have hx' : ∃ αx βx a, Bad2W F x αx βx ∧ a ∈ αi ∧ αx = {y, a} := by
    rcases hx.1.mem_or hxy.symm with h | h
    · obtain ⟨a, ha, e⟩ := A1_ii_aux hF hi' hx h
      exact ⟨_, _, a, hx, ha, e⟩
    · obtain ⟨a, ha, e⟩ := A1_ii_aux hF hi' hx.symm h
      exact ⟨_, _, a, hx.symm, ha, e⟩
  have hz' : ∃ αz βz b, Bad2W F z αz βz ∧ b ∈ αj ∧ αz = {y, b} := by
    rcases hz.1.mem_or hyz with h | h
    · obtain ⟨b, hb, e⟩ := A1_ii_aux hF hj hz h
      exact ⟨_, _, b, hz, hb, e⟩
    · obtain ⟨b, hb, e⟩ := A1_ii_aux hF hj hz.symm h
      exact ⟨_, _, b, hz.symm, hb, e⟩
  obtain ⟨_, βx', a, hx'', ha, rfl⟩ := hx'
  obtain ⟨_, βz', b, hz'', hb, rfl⟩ := hz'
  exact A3_main hF hij hxy hxz hyz hi hj hx'' ha hz'' hb

/-- From the proof of Lemma A.3: if `x ∈ 𝓑₂` with `αx = {y, a}`, then `a ≠ z`. -/
theorem A3_a (hF : IsLoewyFamily F) {i j x y z a : m} {αi αj βx : Finset m} (hxy : x ≠ y)
    (hyz : y ≠ z) (hi : Bad1W F i αi {x, y}) (hj : Bad1W F j αj {y, z})
    (hx : Bad2W F x {y, a} βx) : a ≠ z := by
  obtain ⟨hix, hiy, hiz, hjx, hjy, hjz⟩ := A2_setup hF hxy hyz hi hj
  obtain ⟨hpj, hLj, hRj⟩ := hj
  obtain ⟨hpx, hRx, hLx⟩ := hx
  have hay : a ≠ y := by
    rintro rfl
    have := hpx.2.2.1
    simp at this
  have hαj := hpj.iff_left
  rintro rfl
  refine hF.false_of_compl hRx hLj (fun w ↦ ?_)
    (two_le_card_of_mem (a := y) (b := a) (by simp) (by simp) hay.symm)
    (le_trans hpj.2.2.1 (card_le_card (subset_insert _ _)))
  simp only [mem_insert, mem_singleton, hαj]
  grind

/-- From the proof of Lemma A.4: if `x ∈ 𝓑₂` with `αx = {y, a}`, `a ∈ αi`, then
`a ∉ 𝓑₁ ∪ 𝓑₂`. -/
theorem A4_a (hF : IsLoewyFamily F) {i x y a : m} {αi βx : Finset m}
    (hi : Bad1W F i αi {x, y}) (hx : Bad2W F x {y, a} βx) (ha : a ∈ αi) :
    ¬ Bad1 F a ∧ ¬ Bad2 F a := by
  have hay : a ≠ y := by
    rintro rfl
    have := hx.1.2.2.1
    simp at this
  have hx' : Bad1W (complFam F) x βx {a, y} := by
    rw [pair_comm]; exact (bad2W_iff_bad1W_complFam.1 hx).symm
  refine ⟨?_, fun ha2 ↦ A1_i hF.compl hay hx' (bad2_iff_bad1_complFam.1 ha2)⟩
  rintro ⟨αa, βa, ha1⟩
  -- the type-1 witness of `a` has the side `{y, b}` with `b ∈ βx`
  have key : ∀ {αa βa : Finset m}, Bad1W F a αa βa → y ∈ αa → False := by
    intro αa βa ha1 hya
    have ha1' : Bad2W (complFam F) a αa βa := by
      rw [bad2W_iff_bad1W_complFam, complFam_complFam]; exact ha1
    obtain ⟨b, hb, rfl⟩ := A1_ii_aux hF.compl (by rw [pair_comm]; exact hx') ha1' hya
    obtain ⟨hpi, hLi, hRi⟩ := hi
    obtain ⟨hpa, hLa, hRa⟩ := ha1
    obtain ⟨hpx, hRx, hLx⟩ := hx
    have hβx := hpx.mem_right_iff
    have hβa := hpa.mem_right_iff
    rw [hβx] at hb
    simp only [mem_insert, mem_singleton, not_or] at hb
    have hix : i ≠ x := fun e ↦ hpi.notMem_right (by simp [e])
    have hiy : i ≠ y := fun e ↦ hpi.notMem_right (by simp [e])
    have hia : i ≠ a := fun e ↦ hpi.notMem_left (e ▸ ha)
    have hxa : x ≠ a := fun e ↦ hpx.notMem_left (by simp [e])
    have hxy : x ≠ y := fun e ↦ hpx.notMem_left (by simp [e])
    have hbi : b ≠ i := by
      rintro rfl
      exact A1_i hF (u := b) (v := y) hb.2.1 (by rw [pair_comm]; exact ⟨hpa.symm, hRa, hLa⟩)
        ⟨_, _, ⟨hpi, hLi, hRi⟩⟩
    have hiβa : i ∈ insert a βa := by
      rw [mem_insert, hβa]; simp [hia, hiy, hbi.symm]
    have hxβa : x ∈ insert a βa := by
      rw [mem_insert, hβa]; simp [hxa, hxy, Ne.symm hb.1]
    have hbβa : b ∉ insert a βa := by
      rw [mem_insert, hβa]; simp [hb.2.2]
    have hyβa : y ∉ insert a βa := by
      rw [mem_insert, hβa]; simp [hay.symm]
    have hiβx : i ∈ βx := by rw [hβx]; simp [hix, hiy, hia]
    have hyβx : y ∉ βx := by rw [hβx]; simp
    have h₁ := hF.ri hRi hRa (a := i) (b := b) (by simp) hiβa (by simp [hbi, hb.1, hb.2.1])
      hbβa
    have h₂ := hF.ci h₁ hLx (a := i) (b := y) (mem_inter.2 ⟨by simp, hiβa⟩) hiβx
      (fun h ↦ hyβa (mem_inter.1 h).2) hyβx
    refine hF.false_of_compl hRx h₂ (fun w ↦ ?_)
      (two_le_card_of_mem (a := y) (b := a) (by simp) (by simp) hay.symm)
      (two_le_card_of_mem (a := i) (b := x) (mem_union_left _ (mem_inter.2 ⟨by simp, hiβa⟩))
        (mem_union_left _ (mem_inter.2 ⟨by simp, hxβa⟩)) hix)
    simp only [mem_union, mem_inter, mem_insert, mem_singleton, hβa, hβx]
    grind
  rcases ha1.1.mem_or hay.symm with h | h
  · exact key ha1 h
  · exact key ha1.symm h

omit [DecidableEq m] in
/-- Three distinct elements outside a set bound its complement. -/
theorem card_filter_le_of_three (P : m → Prop) [DecidablePred P] {p q r : m} (hpq : p ≠ q)
    (hpr : p ≠ r) (hqr : q ≠ r) (hp : ¬ P p) (hq : ¬ P q) (hr : ¬ P r) :
    (univ.filter P).card ≤ Fintype.card m - 3 := by
  classical
  have hsub : univ.filter P ⊆ univ \ {p, q, r} := by
    intro w hw
    simp only [mem_filter, mem_univ, true_and] at hw
    simp only [mem_sdiff, mem_univ, mem_insert, mem_singleton, true_and, not_or]
    exact ⟨fun e ↦ hp (e ▸ hw), fun e ↦ hq (e ▸ hw), fun e ↦ hr (e ▸ hw)⟩
  refine (card_le_card hsub).trans ?_
  rw [card_sdiff_of_subset (subset_univ _), card_univ, card_insert_of_notMem (by simp [hpq, hpr]),
    card_pair hqr]

/-- From the proof of Lemma A.4: if moreover `x ∈ 𝓑₂`, there is a further good index `a`. -/
theorem A4_exists (hF : IsLoewyFamily F) {i j x y z : m} {αi αj : Finset m}
    (hxy : x ≠ y) (hyz : y ≠ z) (hi : Bad1W F i αi {x, y})
    (hj : Bad1W F j αj {y, z}) (hx2 : Bad2 F x) :
    ∃ a, a ≠ y ∧ a ≠ z ∧ ¬ Bad1 F a ∧ ¬ Bad2 F a := by
  obtain ⟨αx, βx, hx⟩ := hx2
  have hi' : Bad1W F i αi {y, x} := by rw [pair_comm]; exact hi
  have main : ∀ {αx βx : Finset m}, Bad2W F x αx βx → y ∈ αx →
      ∃ a, a ≠ y ∧ a ≠ z ∧ ¬ Bad1 F a ∧ ¬ Bad2 F a := by
    intro αx βx hx hy
    obtain ⟨a, ha, rfl⟩ := A1_ii_aux hF hi' hx hy
    have hay : a ≠ y := by
      rintro rfl
      have := hx.1.2.2.1
      simp at this
    exact ⟨a, hay, A3_a hF hxy hyz hi hj hx, A4_a hF hi hx ha⟩
  rcases hx.1.mem_or hxy.symm with h | h
  · exact main hx h
  · exact main hx.symm h

open Classical in
/-- **Lemma A.4.** Let `i ≠ j` be in `𝓑₁` with two-element sides `{x, y}` and `{y, z}`
(`x, y, z` distinct). If `n ≥ 6`, there are at most `n - 3` bad indices. -/
theorem A4 (hF : IsLoewyFamily F) (hn : 6 ≤ Fintype.card m) {i j x y z : m} {αi αj : Finset m}
    (hij : i ≠ j) (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) (hi : Bad1W F i αi {x, y})
    (hj : Bad1W F j αj {y, z}) :
    (univ.filter fun w ↦ Bad1 F w ∨ Bad2 F w).card ≤ Fintype.card m - 3 := by
  have hy := A2 hF hn hij hxy hxz hyz hi hj
  have hx1 : ¬ Bad1 F x := A1_i hF hxy hi
  have hz1 : ¬ Bad1 F z := A1_i hF hyz.symm (by rw [pair_comm]; exact hj)
  have h3 := A3 hF hij hxy hxz hyz hi hj
  by_cases hx2 : Bad2 F x
  · obtain ⟨a, hay, haz, ha⟩ := A4_exists hF hxy hyz hi hj hx2
    have hz2 : ¬ Bad2 F z := fun hz2 ↦ h3 ⟨hx2, hz2⟩
    exact card_filter_le_of_three _ hyz hay.symm haz.symm (by tauto) (by tauto) (by tauto)
  by_cases hz2 : Bad2 F z
  · obtain ⟨a, hay, hax, ha⟩ := A4_exists hF hyz.symm hxy.symm
      (by rw [pair_comm]; exact hj) (by rw [pair_comm]; exact hi) hz2
    exact card_filter_le_of_three _ hxy.symm hay.symm hax.symm (by tauto) (by tauto) (by tauto)
  exact card_filter_le_of_three _ hxy hxz hyz (by tauto) (by tauto) (by tauto)

/-- **Lemma A.5**, main case: `x, u ∈ 𝓑₂`, `y, v` good. Loewy's argument, except that the
extra index `a` (resp. `b`) is shown to be good directly by `A4_a` instead of through Lemma A.4. -/
theorem A5_main (hF : IsLoewyFamily F) {i j x y u v : m} {αi αj : Finset m}
    (hxy : x ≠ y) (huv : u ≠ v) (hyv : y ≠ v) (hxu : x ≠ u) (hxv : x ≠ v) (hiu : i ≠ u)
    (hiv : i ≠ v)
    (hi : Bad1W F i αi {x, y}) (hj : Bad1W F j αj {u, v}) (hx : Bad2 F x) (hu : Bad2 F u) :
    ∃ c, c ≠ y ∧ c ≠ v ∧ ¬ Bad1 F c ∧ ¬ Bad2 F c := by
  have hi' : Bad1W F i αi {y, x} := by rw [pair_comm]; exact hi
  have hj' : Bad1W F j αj {v, u} := by rw [pair_comm]; exact hj
  have getx : ∃ a βx, a ∈ αi ∧ Bad2W F x {y, a} βx := by
    obtain ⟨αx, βx, hx⟩ := hx
    rcases hx.1.mem_or hxy.symm with h | h
    · obtain ⟨a, ha, rfl⟩ := A1_ii_aux hF hi' hx h
      exact ⟨a, _, ha, hx⟩
    · obtain ⟨a, ha, rfl⟩ := A1_ii_aux hF hi' hx.symm h
      exact ⟨a, _, ha, hx.symm⟩
  have getu : ∃ b βu, b ∈ αj ∧ Bad2W F u {v, b} βu := by
    obtain ⟨αu, βu, hu⟩ := hu
    rcases hu.1.mem_or huv.symm with h | h
    · obtain ⟨b, hb, rfl⟩ := A1_ii_aux hF hj' hu h
      exact ⟨b, _, hb, hu⟩
    · obtain ⟨b, hb, rfl⟩ := A1_ii_aux hF hj' hu.symm h
      exact ⟨b, _, hb, hu.symm⟩
  obtain ⟨a, βx, ha, hx⟩ := getx
  obtain ⟨b, βu, hb, hu⟩ := getu
  have hay : a ≠ y := by
    rintro rfl
    have := hx.1.2.2.1
    simp at this
  have hbv : b ≠ v := by
    rintro rfl
    have := hu.1.2.2.1
    simp at this
  by_cases hav : a ≠ v
  · exact ⟨a, hay, hav, A4_a hF hi hx ha⟩
  by_cases hby : b ≠ y
  · exact ⟨b, hby, hbv, A4_a hF hj hu hb⟩
  -- `a = v`, `b = y`: c.i. `x.L` and `u.L` against `x.R`
  push Not at hav hby
  have e₁ : v = a := hav.symm
  have e₂ : y = b := hby.symm
  subst e₁ e₂
  exfalso
  obtain ⟨hpx, hRx, hLx⟩ := hx
  obtain ⟨hpu, hRu, hLu⟩ := hu
  have hix : i ≠ x := fun e ↦ hi.1.notMem_right (by simp [e])
  have hiy : i ≠ y := fun e ↦ hi.1.notMem_right (by simp [e])
  have hβx := hpx.mem_right_iff
  have hβu := hpu.mem_right_iff
  have h₁ := hF.ci hLx hLu (a := i) (b := y) (by rw [hβx]; simp [hix, hiy, hiv])
    (by rw [hβu]; simp [hiu, hiy, hiv]) (by rw [hβx]; simp) (by rw [hβu]; simp)
  refine hF.false_of_compl hRx h₁ (fun w ↦ ?_)
    (two_le_card_of_mem (a := y) (b := v) (by simp) (by simp) hyv)
    (two_le_card_of_mem (a := i) (b := x) (by rw [mem_union, hβx]; simp [hix, hiy, hiv])
      (by rw [mem_union, hβu]; simp [hxu, hxy, hxv]) hix)
  simp only [mem_union, mem_insert, mem_singleton, hβx, hβu]
  grind

open Classical in
/-- **Lemma A.5.** Let `i ≠ j` be in `𝓑₁` with disjoint two-element sides `{x, y}` and `{u, v}`.
Then there are at most `n - 3` bad indices. -/
theorem A5 (hF : IsLoewyFamily F) {i j x y u v : m} {αi αj : Finset m} (hxy : x ≠ y)
    (hxu : x ≠ u) (hxv : x ≠ v) (hyu : y ≠ u) (hyv : y ≠ v) (huv : u ≠ v)
    (hi : Bad1W F i αi {x, y}) (hj : Bad1W F j αj {u, v}) :
    (univ.filter fun w ↦ Bad1 F w ∨ Bad2 F w).card ≤ Fintype.card m - 3 := by
  have hx1 : ¬ Bad1 F x := A1_i hF hxy hi
  have hy1 : ¬ Bad1 F y := A1_i hF hxy.symm (by rw [pair_comm]; exact hi)
  have hu1 : ¬ Bad1 F u := A1_i hF huv hj
  have hv1 : ¬ Bad1 F v := A1_i hF huv.symm (by rw [pair_comm]; exact hj)
  have hxy2 := A1_ii hF hxy hi
  have huv2 := A1_ii hF huv hj
  have hiu : i ≠ u := by rintro rfl; exact hu1 ⟨_, _, hi⟩
  have hiv : i ≠ v := by rintro rfl; exact hv1 ⟨_, _, hi⟩
  have hjx : j ≠ x := by rintro rfl; exact hx1 ⟨_, _, hj⟩
  have hjy : j ≠ y := by rintro rfl; exact hy1 ⟨_, _, hj⟩
  by_cases hx2 : Bad2 F x <;> by_cases hy2 : Bad2 F y
  · exact absurd ⟨hx2, hy2⟩ hxy2
  · by_cases hu2 : Bad2 F u
    · obtain ⟨c, hcy, hcv, hc⟩ := A5_main hF hxy huv hyv hxu hxv hiu hiv hi hj hx2 hu2
      have hv2 : ¬ Bad2 F v := fun h ↦ huv2 ⟨hu2, h⟩
      exact card_filter_le_of_three _ hyv hcy.symm hcv.symm (by tauto) (by tauto) (by tauto)
    · by_cases hv2 : Bad2 F v
      · obtain ⟨c, hcy, hcu, hc⟩ := A5_main hF hxy huv.symm hyu hxv hxu hiv hiu hi
          (by rw [pair_comm]; exact hj) hx2 hv2
        exact card_filter_le_of_three _ hyu hcy.symm hcu.symm (by tauto) (by tauto) (by tauto)
      · exact card_filter_le_of_three _ hyu hyv huv (by tauto) (by tauto) (by tauto)
  · by_cases hu2 : Bad2 F u
    · obtain ⟨c, hcx, hcv, hc⟩ := A5_main hF hxy.symm huv hxv hyu hyv hiu hiv
        (by rw [pair_comm]; exact hi) hj hy2 hu2
      have hv2 : ¬ Bad2 F v := fun h ↦ huv2 ⟨hu2, h⟩
      exact card_filter_le_of_three _ hxv hcx.symm hcv.symm (by tauto) (by tauto) (by tauto)
    · by_cases hv2 : Bad2 F v
      · obtain ⟨c, hcx, hcu, hc⟩ := A5_main hF hxy.symm huv.symm hxu hyv hyu hiv hiu
          (by rw [pair_comm]; exact hi) (by rw [pair_comm]; exact hj) hy2 hv2
        exact card_filter_le_of_three _ hxu hcx.symm hcu.symm (by tauto) (by tauto) (by tauto)
      · exact card_filter_le_of_three _ hxu hxv huv (by tauto) (by tauto) (by tauto)
  · rcases not_and_or.1 huv2 with hu2 | hv2
    · exact card_filter_le_of_three _ hxy hxu hyu (by tauto) (by tauto) (by tauto)
    · exact card_filter_le_of_three _ hxy hxv hyv (by tauto) (by tauto) (by tauto)

end Loewy

end Matrix
