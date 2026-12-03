/-
Copyright (c) 2026 University of Washington Math AI Lab. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import DetPoly.Loewy.Appendix

/-!
# Loewy (1986), Theorem 1

**Theorem** (Loewy, *Principal minors and diagonal similarity of matrices*, LAA 78 (1986),
Theorem 1). Let `A, B` be `n × n` matrices over a field, `n ≥ 4`, with `A` irreducible and without
cuts. If `A` and `B` have the same principal minors, then `B` or `Bᵀ` is diagonally similar to
`A`.

This is `Matrix.Loewy.loewyNoCut : LoewyNoCut`, the hypothesis of the same name in
`DetPoly/CGGR/Hypotheses.lean`.

The proof follows Loewy's (p. 50): induction on `n`.

* `n = 4`: CGGR Lemma 3.1 (`exists_hasCut_of_not_diagEquivalent`), applied to the generic
  transform. Loewy cites Hartfiel–Loewy, Theorem 5.
* `n ≥ 5`: pass to `G = (A + X)^adj` and `H = (B + X)^adj` over `𝔽(x)`. By Loewy's Lemma 6
  (`isBad_of_hasCut`) and Appendix (`card_isBad_le`), at least three principal submatrices `G(i)`
  have no cut; by induction `G(i) ~DE H(i)` for these, i.e. `i ∈ S₁(G, H) ∪ S₂(G, H)`. Lemma 5
  (`diagSimilar_of_three`) and the pair-swap argument (`diagEquivalent_or_hasCut`, which replaces
  Loewy's Theorems 2 and 4) give `G ~DE H` (`diagEquivalent_of_three`). Finally `A ~DE B`.

The induction runs over fields in universe `max u w` (`loewy_aux`), which is stable under the
generic field construction; `ULift` gives the statement in every universe.
-/

@[expose] public section

namespace Matrix

namespace Loewy

open Finset

universe u v w

section Cases

variable {K m : Type*} [Field K] [Fintype m] [DecidableEq m] {P Q : Matrix m m K}

omit [Fintype m] in
/-- If `T₁ ∪ T₂` has at least three elements, then `T₁` or `T₂` has three elements, or one of them
has two elements and the other an element outside these two. -/
theorem three_cases (T₁ T₂ : Finset m) (h : 3 ≤ (T₁ ∪ T₂).card) :
    2 < T₁.card ∨ 2 < T₂.card ∨ (∃ a ∈ T₁, ∃ b ∈ T₁, ∃ c ∈ T₂, a ≠ b ∧ c ≠ a ∧ c ≠ b) ∨
      (∃ a ∈ T₂, ∃ b ∈ T₂, ∃ c ∈ T₁, a ≠ b ∧ c ≠ a ∧ c ≠ b) := by
  by_cases h₁ : 2 < T₁.card
  · exact .inl h₁
  by_cases h₂ : 2 < T₂.card
  · exact .inr (.inl h₂)
  right; right
  have hu := card_union_add_card_inter T₁ T₂
  have hs₁ := card_sdiff_add_card_inter T₂ T₁
  have hs₂ := card_sdiff_add_card_inter T₁ T₂
  rw [inter_comm] at hs₁
  by_cases h1 : T₁.card = 2
  · left
    obtain ⟨a, b, hab, hT₁⟩ := card_eq_two.1 h1
    obtain ⟨c, hc⟩ : (T₂ \ T₁).Nonempty := by
      rw [← card_pos]
      omega
    rw [mem_sdiff, hT₁] at hc
    simp only [mem_insert, mem_singleton, not_or] at hc
    exact ⟨a, by simp [hT₁], b, by simp [hT₁], c, hc.1, hab, hc.2.1, hc.2.2⟩
  · right
    have h2 : T₂.card = 2 := by omega
    obtain ⟨a, b, hab, hT₂⟩ := card_eq_two.1 h2
    obtain ⟨c, hc⟩ : (T₁ \ T₂).Nonempty := by
      rw [← card_pos]
      omega
    rw [mem_sdiff, hT₂] at hc
    simp only [mem_insert, mem_singleton, not_or] at hc
    exact ⟨a, by simp [hT₂], b, by simp [hT₂], c, hc.1, hab, hc.2.1, hc.2.2⟩

omit [DecidableEq m] in
/-- With at least four indices, there is one outside any three. -/
theorem exists_ne_of_four (hn : 4 ≤ Fintype.card m) (a b c : m) :
    ∃ d, d ≠ a ∧ d ≠ b ∧ d ≠ c := by
  classical
  have : ({a, b, c} : Finset m).card < (univ : Finset m).card := by
    rw [card_univ]
    exact lt_of_le_of_lt (card_le_three) (by omega)
  obtain ⟨d, -, hd⟩ := exists_mem_notMem_of_card_lt_card this
  simp only [mem_insert, mem_singleton, not_or] at hd
  exact ⟨d, hd⟩

/-- **The step of Loewy's Theorem 1** (p. 50). Let `P` have nonzero off-diagonal entries and no
cut, and `P ~PME Q`. If at least three indices lie in `S₁(P, Q) ∪ S₂(P, Q)`, then `P ~DE Q`. -/
theorem diagEquivalent_of_three (hP : P.OffDiagNeZero) (hX : ∀ X, ¬ P.HasCut X)
    (h : P.PrincipalMinorEquivalent Q) (hn : 4 ≤ Fintype.card m) (T : Finset m)
    (hT : 3 ≤ T.card) (hS : ∀ i ∈ T, InS₁ P Q i ∨ InS₂ P Q i) : DiagEquivalent P Q := by
  classical
  set T₁ := T.filter (InS₁ P Q)
  set T₂ := T.filter (InS₂ P Q)
  have hsub : T ⊆ T₁ ∪ T₂ := by
    intro i hi
    rcases hS i hi with h' | h'
    · exact mem_union_left _ (mem_filter.2 ⟨hi, h'⟩)
    · exact mem_union_right _ (mem_filter.2 ⟨hi, h'⟩)
  have hS₁ : ∀ i ∈ T₁, InS₁ P Q i := fun i hi ↦ (mem_filter.1 hi).2
  have hS₂ : ∀ i ∈ T₂, InS₂ P Q i := fun i hi ↦ (mem_filter.1 hi).2
  rcases three_cases T₁ T₂ (hT.trans (card_le_card hsub)) with h₁ | h₂ | h₃ | h₄
  · obtain ⟨a, ha, b, hb, c, hc, hab, hac, hbc⟩ := two_lt_card.1 h₁
    obtain ⟨d, hda, hdb, hdc⟩ := exists_ne_of_four hn a b c
    exact .inl (diagSimilar_of_three hP h hab hac hbc hda hdb hdc (hS₁ a ha) (hS₁ b hb)
      (hS₁ c hc))
  · obtain ⟨a, ha, b, hb, c, hc, hab, hac, hbc⟩ := two_lt_card.1 h₂
    obtain ⟨d, hda, hdb, hdc⟩ := exists_ne_of_four hn a b c
    exact .inr (diagSimilar_of_three hP h.transpose_right hab hac hbc hda hdb hdc (hS₂ a ha)
      (hS₂ b hb) (hS₂ c hc))
  · obtain ⟨a, ha, b, hb, c, hc, hab, hca, hcb⟩ := h₃
    obtain ⟨r, hra, hrb, hrc⟩ := exists_ne_of_four hn a b c
    rcases diagEquivalent_or_hasCut hP h hab (Ne.symm hca) (Ne.symm hcb) hra hrb hrc (hS₁ a ha)
      (hS₁ b hb) (hS₂ c hc) with hd | ⟨X, hXP⟩
    · exact hd
    · exact absurd hXP (hX X)
  · obtain ⟨a, ha, b, hb, c, hc, hab, hca, hcb⟩ := h₄
    obtain ⟨r, hra, hrb, hrc⟩ := exists_ne_of_four hn a b c
    have hc' : InS₂ P Qᵀ c := by
      unfold InS₂
      rw [transpose_transpose]
      exact hS₁ c hc
    rcases diagEquivalent_or_hasCut hP h.transpose_right hab (Ne.symm hca) (Ne.symm hcb) hra hrb
      hrc (hS₂ a ha) (hS₂ b hb) hc' with hd | ⟨X, hXP⟩
    · exact hd.of_transpose_right
    · exact absurd hXP (hX X)

end Cases

/-- **Loewy's Theorem 1** for fields in universe `max u w`, by strong induction on the size. -/
theorem loewy_aux (k : ℕ) :
    ∀ (K : Type (max u w)) [Field K] (m : Type u) [Fintype m] [DecidableEq m]
      (A B : Matrix m m K), Fintype.card m = k → 4 ≤ k → A.IsIrred → (∀ X, ¬ A.HasCut X) →
        A.PrincipalMinorEquivalent B → DiagEquivalent A B := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
  intro K _ m _ _ A B hk h4 hA hX h
  -- The generic transform `G = (A + X)^adj`, `H = (B + X)^adj` over `K(x)`.
  set G := A.genericCharmatrix.adjugate with hG
  set H := B.genericCharmatrix.adjugate with hH
  have hGd : G.OffDiagNeZero := offDiagNeZero_adjugate_genericCharmatrix hA
  have hGX : ∀ X, ¬ G.HasCut X := fun X hXG ↦
    hX X ((hasCut_map_iff _).1 ((hasCut_adjugate_add_diagonal_iff
      (isUnit_det_genericCharmatrix A)).1 hXG))
  have hGH : G.PrincipalMinorEquivalent H :=
    (h.map (genericMap K m)).adjugate_add_diagonal (genericDiag K m)
  suffices hDE : DiagEquivalent G H by
    have hdet : A.genericCharmatrix.det = B.genericCharmatrix.det :=
      ((h.map (genericMap K m)).add_diagonal (genericDiag K m)).det_eq
    have h₁ := DiagEquivalent.of_adjugate (isUnit_det_genericCharmatrix A) hdet hDE
    rw [genericCharmatrix, genericCharmatrix] at h₁
    exact (DiagEquivalent.of_map (genericMap K m) hA h₁.of_add_diagonal.symm).symm
  rcases (show k = 4 ∨ 5 ≤ k by omega) with rfl | h5
  · -- `n = 4`: CGGR Lemma 3.1
    by_contra hne
    obtain ⟨X, hXG, -⟩ := exists_hasCut_of_not_diagEquivalent hk hGd hGH hne
    exact hGX X hXG
  · -- `n ≥ 5`: at least three indices `i` with `G(i)` cut-free
    classical
    have hbad := card_isBad_le hA hX (hk ▸ h5)
    have hT : 3 ≤ (univ.filter fun i ↦ ¬ IsBad A i).card := by
      have := card_filter_add_card_filter_not (s := (univ : Finset m)) (fun i ↦ IsBad A i)
      rw [card_univ] at this
      omega
    refine diagEquivalent_of_three hGd hGX hGH (by omega) _ hT fun i hi ↦ ?_
    have hgood : ∀ X, ¬ (G.principalSubmatrix {i}ᶜ).HasCut X := fun X hXi ↦
      (mem_filter.1 hi).2 (isBad_of_hasCut hX hXi)
    have hcard : Fintype.card ↥({i}ᶜ : Finset m) = k - 1 := by
      rw [Fintype.card_coe, card_compl, card_singleton, hk]
    exact ih (k - 1) (by omega) _ _ (G.principalSubmatrix {i}ᶜ) (H.principalSubmatrix {i}ᶜ)
      hcard (by omega) (hGd.principalSubmatrix _).isIrred hgood (hGH.principalSubmatrix _)

/-- **Loewy (1986), Theorem 1.** An irreducible matrix of size at least `4` without cuts is
diagonally equivalent to every matrix with the same principal minors. -/
theorem loewyNoCut : LoewyNoCut.{u, v} := by
  intro 𝕂 _ m _ _ A B hn hA hX h
  let f : 𝕂 →+* ULift.{u} 𝕂 := ULift.ringEquiv.symm.toRingHom
  have := loewy_aux.{u, v} (Fintype.card m) (ULift.{u} 𝕂) m (A.map f) (B.map f) rfl hn
    ((isIrred_map_iff f).2 hA) (fun X hXm ↦ hX X ((hasCut_map_iff f).1 hXm)) (h.map f)
  exact (DiagEquivalent.of_map f hA this.symm).symm

end Loewy

end Matrix
