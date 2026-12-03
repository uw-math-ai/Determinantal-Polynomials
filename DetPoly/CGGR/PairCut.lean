/-
Copyright (c) 2026 University of Washington Math AI Lab. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import DetPoly.CGGR.CutCalculus

/-!
# CGGR Lemmas 3.5 and 3.6: minimal cuts of principal minor equivalent matrices

Let `A` and `B` have nonzero off-diagonal entries and the same principal minors.

* `HasCutIn.pairCut` (CGGR Lemma 3.5, relative to a principal submatrix `A[U]`): if `{a, b}` is a
  cut of `A[U]`, then either it is a cut of `B[U]`, or `B[U]` has the two cuts `P + a` and
  `P + b` for some `P ⊆ U \ {a, b}` with nonempty complement.
* `IsMinimalCut.hasCut_of_three_le` (CGGR Lemma 3.6): a minimal cut of `A` with at least three
  elements is a cut of `B`.
* `exists_hasCut_cutTranspose`: the combination used by the induction. A minimal cut `S` of `A`
  is a cut of `B`, or of `ct_X(B)` for some cut `X` of `B`.

## The two-element case

For `t ∈ U \ {a, b}`, Hartfiel–Loewy on the triangle `{a, b, t}` says that it is *straight*
(`A[{a,b,t}] ~DS B[{a,b,t}]`) or *flipped* (`~DS` the transpose). With the cut `{a, b}` of `A`
fixing `A t a / A t b`, the ratio `B t a / B t b` takes one value on straight triangles and one on
flipped ones (`triangle_straight_or_flipped`, `ratio_eq_of_straight` and relatives). If `{a, b}`
is not a cut of `B[U]`, some triangle `s` is straight and some `t` is not. Then CGGR Lemma 3.1
(`BaseCaseFour`) on `{a, b, s, t}` makes `{a, s} | {b, t}` a cut of `B[{a, b, s, t}]`
(`cross_of_baseCaseFour`), and these relations, for all such `s` and `t`, make `P + a` and
`P + b` cuts of `B[U]`, where `P` is the set of straight triangles.
-/

@[expose] public section

namespace Matrix

section Triangle

variable {𝕂 n : Type*} [Field 𝕂] [Fintype n] [DecidableEq n] {A B : Matrix n n 𝕂}

omit [Fintype n] in
/-- Hartfiel–Loewy on a triangle `{a, b, t}`: the ratio `B t a / B t b` is either the straight
value `(A t a / A t b) (B b a / A b a)` or the flipped value `(A a t / A b t) (B b a / A a b)`. -/
theorem triangle_straight_or_flipped (hA : A.OffDiagNeZero) (h : A.PrincipalMinorEquivalent B)
    {a b t : n} (hab : a ≠ b) (hat : a ≠ t) (hbt : b ≠ t) :
    B t a * A t b * A b a = A t a * B b a * B t b ∨
      B t a * A a b * A b t = A a t * B b a * B t b := by
  have hB := hA.of_principalMinorEquivalent h
  set U : Finset n := {a, b, t}
  have hd : DiagEquivalent (A.principalSubmatrix U) (B.principalSubmatrix U) :=
    diagEquivalent_of_card_le_three (hA.principalSubmatrix U).isIrred
      (by rw [Fintype.card_coe]; exact Finset.card_le_three) (h.principalSubmatrix U)
  rcases hd.cycle_eq (r := a) (by simp [U]) with hc | hc
  · have hα := hc b (by simp [U]) t (by simp [U])
    left
    apply mul_left_cancel₀ (mul_ne_zero (hA a b hab) (hB b t hbt))
    linear_combination (B t a * A t b * B b t) * h.mul_eq a b +
      (A a b * A t a * B b a) * h.mul_eq b t - (A t b * B b a) * hα
  · have hβ := hc b (by simp [U]) t (by simp [U])
    simp only [transpose_apply] at hβ
    right
    apply mul_left_cancel₀ (hB a t hat)
    linear_combination (-(A a b * A b t)) * h.mul_eq a t + A a t * hβ

end Triangle

section Ratios

variable {𝕂 n : Type*} [Field 𝕂] {A B : Matrix n n 𝕂}

/-- Two straight triangles give the same ratio. -/
theorem ratio_eq_of_straight {a b s t : n} (hA : A.OffDiagNeZero) (hab : a ≠ b) (hbs : b ≠ s)
    (hbt : b ≠ t) (hA₂ : A s a * A t b = A s b * A t a)
    (hs : B s a * A s b * A b a = A s a * B b a * B s b)
    (ht : B t a * A t b * A b a = A t a * B b a * B t b) :
    B s a * B t b = B s b * B t a := by
  apply mul_left_cancel₀ (mul_ne_zero (mul_ne_zero (hA s b hbs.symm) (hA t b hbt.symm))
    (hA b a hab.symm))
  linear_combination (B t b * A t b) * hs - (B s b * A s b) * ht +
    (B b a * B s b * B t b) * hA₂

/-- Two flipped triangles give the same ratio. -/
theorem ratio_eq_of_flipped {a b s t : n} (hA : A.OffDiagNeZero) (hab : a ≠ b) (hbs : b ≠ s)
    (hbt : b ≠ t) (hA₁ : A a s * A b t = A a t * A b s)
    (hs : B s a * A a b * A b s = A a s * B b a * B s b)
    (ht : B t a * A a b * A b t = A a t * B b a * B t b) :
    B s a * B t b = B s b * B t a := by
  apply mul_left_cancel₀ (mul_ne_zero (mul_ne_zero (hA a b hab) (hA b s hbs)) (hA b t hbt))
  linear_combination (B t b * A b t) * hs - (B s b * A b s) * ht +
    (B b a * B s b * B t b) * hA₁

/-- A triangle with the same ratio as a straight one is straight. -/
theorem straight_of_ratio_eq {a b s t : n} (hB : B.OffDiagNeZero) (hA : A.OffDiagNeZero)
    (hbs : b ≠ s) (hA₂ : A s a * A t b = A s b * A t a)
    (hs : B s a * A s b * A b a = A s a * B b a * B s b) (he : B s a * B t b = B s b * B t a) :
    B t a * A t b * A b a = A t a * B b a * B t b := by
  apply mul_left_cancel₀ (mul_ne_zero (hB s b hbs.symm) (hA s b hbs.symm))
  linear_combination (-(A t b * A b a * A s b)) * he + (A t b * B t b) * hs +
    (B b a * B t b * B s b) * hA₂

/-- The second ratio condition follows from the first, through the 2-cycles. -/
theorem ratio_eq_of_ratio_eq [DecidableEq n] (hB : B.OffDiagNeZero)
    (h : A.PrincipalMinorEquivalent B) {a b s t : n} (has : a ≠ s) (hbt : b ≠ t)
    (hA₁ : A a s * A b t = A a t * A b s) (hA₂ : A s a * A t b = A s b * A t a)
    (he : B s a * B t b = B s b * B t a) : B a s * B b t = B a t * B b s := by
  apply mul_left_cancel₀ (mul_ne_zero (hB s a has.symm) (hB t b hbt.symm))
  linear_combination (A s a * A t b) * hA₁ + (A a t * A b s) * hA₂ -
    (A b t * A t b) * h.mul_eq a s - (B a s * B s a) * h.mul_eq b t +
    (A b s * A s b) * h.mul_eq a t + (B a t * B t a) * h.mul_eq b s - (B a t * B b s) * he

end Ratios

section BaseCaseFour

universe u v

variable {𝕂 : Type v} [Field 𝕂] {n : Type u} [Fintype n] [DecidableEq n] {A B : Matrix n n 𝕂}

/-- Three distinct elements of a finset give `3 ≤ card`. -/
theorem three_le_card_of_mem {α : Type*} {Y : Finset α} {x y z : α} (hxy : x ≠ y)
    (hxz : x ≠ z) (hyz : y ≠ z) (hx : x ∈ Y) (hy : y ∈ Y) (hz : z ∈ Y) : 3 ≤ Y.card := by
  classical
  have hsub : ({x, y, z} : Finset α) ⊆ Y := by simp [Finset.insert_subset_iff, hx, hy, hz]
  calc 3 = ({x, y, z} : Finset α).card := by
        rw [Finset.card_insert_of_notMem (by simp [hxy, hxz]), Finset.card_pair hyz]
    _ ≤ Y.card := Finset.card_le_card hsub

omit [Fintype n] in
/-- The four-vertex step of CGGR Lemma 3.5. Let `{a, b}` be a cut of `A[{a, b, s, t}]` that is
not a cut of `B[{a, b, s, t}]`. By CGGR Lemma 3.1, `A` and `B` have a common cut `X` there, and
`ct_X(A) ~DE B`. By CGGR Lemma 3.2(2), `{a, b} ∆ X` is a cut of `B` too, and one of `X`,
`{a, b} ∆ X` separates `{a, s}` from `{b, t}`. -/
theorem cross_of_baseCaseFour (h4 : BaseCaseFour.{u, v}) (hA : A.OffDiagNeZero)
    (h : A.PrincipalMinorEquivalent B) {a b s t : n} (hab : a ≠ b) (has : a ≠ s) (hat : a ≠ t)
    (hbs : b ≠ s) (hbt : b ≠ t) (hst : s ≠ t) (hA₁ : A a s * A b t = A a t * A b s)
    (hA₂ : A s a * A t b = A s b * A t a) (hB : B s a * B t b ≠ B s b * B t a) :
    B s t * B a b = B s b * B a t ∧ B t s * B b a = B t a * B b s := by
  set U : Finset n := {a, b, s, t} with hU
  have hcard : Fintype.card U = 4 := by
    rw [Fintype.card_coe, hU, Finset.card_insert_of_notMem (by simp [hab, has, hat]),
      Finset.card_insert_of_notMem (by simp [hbs, hbt]), Finset.card_pair hst]
  set a' : U := ⟨a, by simp [hU]⟩
  set b' : U := ⟨b, by simp [hU]⟩
  set s' : U := ⟨s, by simp [hU]⟩
  set t' : U := ⟨t, by simp [hU]⟩
  have hab' : a' ≠ b' := fun e ↦ hab (congrArg Subtype.val e)
  have has' : a' ≠ s' := fun e ↦ has (congrArg Subtype.val e)
  have hat' : a' ≠ t' := fun e ↦ hat (congrArg Subtype.val e)
  have hbs' : b' ≠ s' := fun e ↦ hbs (congrArg Subtype.val e)
  have hbt' : b' ≠ t' := fun e ↦ hbt (congrArg Subtype.val e)
  have hst' : s' ≠ t' := fun e ↦ hst (congrArg Subtype.val e)
  have hx : ∀ x : U, x = a' ∨ x = b' ∨ x = s' ∨ x = t' := by
    rintro ⟨x, hx⟩
    simp only [hU, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact .inl rfl
    · exact .inr (.inl rfl)
    · exact .inr (.inr (.inl rfl))
    · exact .inr (.inr (.inr rfl))
  set A' := A.principalSubmatrix U
  set B' := B.principalSubmatrix U
  set S' : Finset U := {a', b'} with hS'
  have hS'card : S'.card = 2 := Finset.card_pair hab'
  have hS'ccard : S'ᶜ.card = 2 := by rw [Finset.card_compl, hcard, hS'card]
  have hS'mem : ∀ x : U, x ∈ S' ↔ x = a' ∨ x = b' := fun x ↦ by simp [hS']
  have hS'c : ∀ x : U, x ∉ S' ↔ x = s' ∨ x = t' := by
    intro x
    rw [hS'mem]
    rcases hx x with rfl | rfl | rfl | rfl <;>
      simp [hab', has', hat', hbs', hbt', hst', hab'.symm, has'.symm, hat'.symm, hbs'.symm,
        hbt'.symm, hst'.symm]
  -- `{a, b}` is a cut of `A[U]` but not of `B[U]`
  have hA'S : A'.HasCut S' := by
    refine hasCut_iff_cross.2 ⟨hS'card.ge, hS'ccard.ge, fun i hi k hk j hj l hl ↦ ?_,
      fun i hi k hk j hj l hl ↦ ?_⟩ <;>
    · rw [hS'mem] at hi hk
      rw [hS'c] at hj hl
      rcases hi with rfl | rfl <;> rcases hk with rfl | rfl <;> rcases hj with rfl | rfl <;>
        rcases hl with rfl | rfl <;>
        first
        | ring
        | exact hA₁ | exact hA₁.symm | exact hA₂ | exact hA₂.symm
        | (change A _ _ * A _ _ = A _ _ * A _ _; linear_combination hA₁)
        | (change A _ _ * A _ _ = A _ _ * A _ _; linear_combination -hA₁)
        | (change A _ _ * A _ _ = A _ _ * A _ _; linear_combination hA₂)
        | (change A _ _ * A _ _ = A _ _ * A _ _; linear_combination -hA₂)
  have hB'S : ¬ B'.HasCut S' := fun hc ↦
    hB ((hasCut_iff_cross.1 hc).2.2.2 a' ((hS'mem a').2 (.inl rfl)) b'
      ((hS'mem b').2 (.inr rfl)) s' ((hS'c s').2 (.inl rfl)) t' ((hS'c t').2 (.inr rfl)))
  -- relations from a cut separating `{a, s}` from `{b, t}`
  have extract : ∀ Y : Finset U, B'.HasCut Y →
      ((a' ∈ Y ∧ s' ∈ Y ∧ b' ∉ Y ∧ t' ∉ Y) ∨ (b' ∈ Y ∧ t' ∈ Y ∧ a' ∉ Y ∧ s' ∉ Y)) →
      B s t * B a b = B s b * B a t ∧ B t s * B b a = B t a * B b s := by
    intro Y hY hmem
    have hc := hasCut_iff_cross.1 hY
    rcases hmem with ⟨ha, hs, hb, ht⟩ | ⟨hb, ht, ha, hs⟩
    · have e₁ : B a b * B s t = B a t * B s b := hc.2.2.1 a' ha s' hs b' hb t' ht
      have e₂ : B b a * B t s = B b s * B t a := hc.2.2.2 a' ha s' hs b' hb t' ht
      exact ⟨by linear_combination e₁, by linear_combination e₂⟩
    · have e₁ : B b a * B t s = B b s * B t a := hc.2.2.1 b' hb t' ht a' ha s' hs
      have e₂ : B a b * B s t = B a t * B s b := hc.2.2.2 b' hb t' ht a' ha s' hs
      exact ⟨by linear_combination e₂, by linear_combination e₁⟩
  rcases h4 𝕂 U A' B' hcard (hA.principalSubmatrix U) (h.principalSubmatrix U) with
    hDE | ⟨⟨X, hXA, hXB⟩, hall⟩
  · exact absurd (hDE.hasCut_iff.1 hA'S) hB'S
  obtain ⟨p, q, u, v, hf⟩ := hXA.exists_isCutFactorization
  have hct := hall X p q u v hXA hXB hf
  have hXcard : X.card = 2 := by
    have h₁ := hXA.1
    have h₂ := hXA.2.1
    rw [Finset.card_compl, hcard] at h₂
    omega
  have hXccard : Xᶜ.card = 2 := by rw [Finset.card_compl, hcard, hXcard]
  -- exactly one of `a, b` and exactly one of `s, t` lies in `X`
  have hF₁ : (a' ∈ X ∧ b' ∉ X) ∨ (a' ∉ X ∧ b' ∈ X) := by
    by_cases ha : a' ∈ X <;> by_cases hb : b' ∈ X
    · exfalso
      have : S' = X := Finset.eq_of_subset_of_card_le
        (by simp [hS', Finset.insert_subset_iff, ha, hb]) (by omega)
      exact hB'S (this ▸ hXB)
    · exact .inl ⟨ha, hb⟩
    · exact .inr ⟨ha, hb⟩
    · exfalso
      have : S' = Xᶜ := Finset.eq_of_subset_of_card_le
        (by simp [hS', Finset.insert_subset_iff, ha, hb]) (by omega)
      exact hB'S (this ▸ hXB.compl)
  have hF₂ : (s' ∈ X ∧ t' ∉ X) ∨ (s' ∉ X ∧ t' ∈ X) := by
    by_cases hs : s' ∈ X <;> by_cases ht : t' ∈ X
    · exfalso
      rcases hF₁ with ⟨ha, -⟩ | ⟨-, hb⟩
      · have := three_le_card_of_mem has' hat' hst' ha hs ht; omega
      · have := three_le_card_of_mem hbs' hbt' hst' hb hs ht; omega
    · exact .inl ⟨hs, ht⟩
    · exact .inr ⟨hs, ht⟩
    · exfalso
      rw [← Finset.mem_compl] at hs ht
      rcases hF₁ with ⟨-, hb⟩ | ⟨ha, -⟩
      · have := three_le_card_of_mem hbs' hbt' hst' (Finset.mem_compl.2 hb) hs ht; omega
      · have := three_le_card_of_mem has' hat' hst' (Finset.mem_compl.2 ha) hs ht; omega
  have hsS : s' ∉ S' := (hS'c s').2 (.inl rfl)
  have htS : t' ∉ S' := (hS'c t').2 (.inr rfl)
  have haS : a' ∈ S' := (hS'mem a').2 (.inl rfl)
  have hbS : b' ∈ S' := (hS'mem b').2 (.inr rfl)
  -- `{a, b} ∆ X` is a cut of `ct_X(A[U])`, hence of `B[U]`
  have hY : B'.HasCut (symmDiff S' X) := by
    refine hct.hasCut_iff.1 (hA'S.cutTranspose_symmDiff (hA.principalSubmatrix U) hf ?_ ?_ ?_ ?_)
    · rcases hF₂ with ⟨hs, -⟩ | ⟨-, ht⟩
      · exact ⟨s', Finset.mem_sdiff.2 ⟨hs, hsS⟩⟩
      · exact ⟨t', Finset.mem_sdiff.2 ⟨ht, htS⟩⟩
    · rcases hF₁ with ⟨ha, -⟩ | ⟨-, hb⟩
      · exact ⟨a', Finset.mem_inter.2 ⟨haS, ha⟩⟩
      · exact ⟨b', Finset.mem_inter.2 ⟨hbS, hb⟩⟩
    · rcases hF₁ with ⟨-, hb⟩ | ⟨ha, -⟩
      · exact ⟨b', Finset.mem_sdiff.2 ⟨hbS, hb⟩⟩
      · exact ⟨a', Finset.mem_sdiff.2 ⟨haS, ha⟩⟩
    · rcases hF₂ with ⟨-, ht⟩ | ⟨hs, -⟩
      · exact ⟨t', by simp [htS, ht]⟩
      · exact ⟨s', by simp [hsS, hs]⟩
  rcases hF₁ with ⟨ha, hb⟩ | ⟨ha, hb⟩ <;> rcases hF₂ with ⟨hs, ht⟩ | ⟨hs, ht⟩
  · exact extract X hXB (.inl ⟨ha, hs, hb, ht⟩)
  · exact extract _ hY (.inr ⟨by simp [Finset.mem_symmDiff, hbS, hb],
      by simp [Finset.mem_symmDiff, htS, ht], by simp [Finset.mem_symmDiff, haS, ha],
      by simp [Finset.mem_symmDiff, hsS, hs]⟩)
  · exact extract _ hY (.inl ⟨by simp [Finset.mem_symmDiff, haS, ha],
      by simp [Finset.mem_symmDiff, hsS, hs], by simp [Finset.mem_symmDiff, hbS, hb],
      by simp [Finset.mem_symmDiff, htS, ht]⟩)
  · exact extract X hXB (.inr ⟨hb, ht, ha, hs⟩)

omit [Fintype n] in
/-- If, for all `s ∈ P` and `t ∈ (U \ {a, b}) \ P`, the vertices `a, s` are separated from
`b, t` in `B[{a, b, s, t}]`, then `P + a` is a cut of `B[U]`. -/
theorem hasCutIn_insert_of_cross (hB : B.OffDiagNeZero) {U P : Finset n} {a b : n} (hab : a ≠ b)
    (haU : a ∈ U) (hP : P ⊆ U \ {a, b}) (hPne : P.Nonempty) {t₀ : n}
    (ht₀ : t₀ ∈ (U \ {a, b}) \ P) (hbU : b ∈ U)
    (hcross : ∀ s ∈ P, ∀ t ∈ (U \ {a, b}) \ P,
      B s t * B a b = B s b * B a t ∧ B t s * B b a = B t a * B b s) :
    B.HasCutIn U (insert a P) := by
  have haP : a ∉ P := fun h ↦ by simpa using hP h
  have hmem : ∀ j ∈ U \ insert a P, j = b ∨ j ∈ (U \ {a, b}) \ P := by
    intro j hj
    simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton, not_or] at hj ⊢
    tauto
  have ht₀' : t₀ ∈ U \ insert a P := by
    simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton, not_or] at ht₀ ⊢
    tauto
  have hb' : b ∈ U \ insert a P := by
    simp only [Finset.mem_sdiff, Finset.mem_insert, not_or]
    exact ⟨hbU, hab.symm, fun h ↦ by simpa using hP h⟩
  have hbt₀ : b ≠ t₀ := by
    rintro rfl
    simp at ht₀
  refine hasCutIn_of_pivot (Finset.insert_subset haU (hP.trans Finset.sdiff_subset)) ?_
    (Finset.one_lt_card.2 ⟨b, hb', t₀, ht₀', hbt₀⟩) (hB a b hab) (hB b a hab.symm) ?_ ?_
  · rw [Finset.card_insert_of_notMem haP]
    have := hPne.card_pos
    omega
  · intro i hi j hj
    rcases Finset.mem_insert.1 hi with rfl | hi
    · ring
    rcases hmem j hj with rfl | hj
    · ring
    exact (hcross i hi j hj).1
  · intro i hi j hj
    rcases Finset.mem_insert.1 hi with rfl | hi
    · ring
    rcases hmem j hj with rfl | hj
    · ring
    rw [(hcross i hi j hj).2, mul_comm]

omit [Fintype n] in
/-- **CGGR Lemma 3.5**, inside a principal submatrix `A[U]`. If `{a, b}` is a cut of `A[U]`,
then either it is a cut of `B[U]`, or `B[U]` has the cuts `P + a` and `P + b` for some nonempty
`P ⊆ U \ {a, b}` with nonempty complement in `U \ {a, b}`. -/
theorem HasCutIn.pairCut (h4 : BaseCaseFour.{u, v}) (hA : A.OffDiagNeZero)
    (h : A.PrincipalMinorEquivalent B) {U : Finset n} {a b : n} (hab : a ≠ b)
    (hS : A.HasCutIn U {a, b}) :
    B.HasCutIn U {a, b} ∨ ∃ P ⊆ U \ {a, b}, P.Nonempty ∧ ((U \ {a, b}) \ P).Nonempty ∧
      B.HasCutIn U (insert a P) ∧ B.HasCutIn U (insert b P) := by
  have hB := hA.of_principalMinorEquivalent h
  have haU : a ∈ U := hS.1 (by simp)
  have hbU : b ∈ U := hS.1 (by simp)
  have hW : ∀ t ∈ U \ {a, b}, a ≠ t ∧ b ≠ t := fun t ht ↦ by
    simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton, not_or] at ht
    exact ⟨Ne.symm ht.2.1, Ne.symm ht.2.2⟩
  have hA₁ : ∀ s ∈ U \ {a, b}, ∀ t ∈ U \ {a, b}, A a s * A b t = A a t * A b s :=
    fun s hs t ht ↦ hS.2.2.2.1 a (by simp) b (by simp) s hs t ht
  have hA₂ : ∀ s ∈ U \ {a, b}, ∀ t ∈ U \ {a, b}, A s a * A t b = A s b * A t a :=
    fun s hs t ht ↦ by
      have := hS.2.2.2.2 a (by simp) b (by simp) s hs t ht
      simp only [transpose_apply] at this
      linear_combination this
  -- Hartfiel–Loewy on each triangle `{a, b, t}`
  have hHL : ∀ t ∈ U \ {a, b}, B t a * A t b * A b a = A t a * B b a * B t b ∨
      B t a * A a b * A b t = A a t * B b a * B t b := fun t ht ↦
    triangle_straight_or_flipped hA h hab (hW t ht).1 (hW t ht).2
  by_cases hall : ∀ s ∈ U \ {a, b}, ∀ t ∈ U \ {a, b}, B s a * B t b = B s b * B t a
  · -- all triangles give the same ratio: `{a, b}` is a cut of `B[U]`
    left
    refine ⟨hS.1, hS.2.1, hS.2.2.1, fun i hi k hk j hj l hl ↦ ?_, fun i hi k hk j hj l hl ↦ ?_⟩
    · have e := ratio_eq_of_ratio_eq hB h (hW j hj).1 (hW l hl).2 (hA₁ j hj l hl) (hA₂ j hj l hl)
        (hall j hj l hl)
      simp only [Finset.mem_insert, Finset.mem_singleton] at hi hk
      rcases hi with rfl | rfl <;> rcases hk with rfl | rfl
      · ring
      · exact e
      · linear_combination -e
      · ring
    · have e := hall j hj l hl
      simp only [Finset.mem_insert, Finset.mem_singleton] at hi hk
      simp only [transpose_apply]
      rcases hi with rfl | rfl <;> rcases hk with rfl | rfl
      · ring
      · linear_combination e
      · linear_combination -e
      · ring
  · -- some triangle is straight and some is not
    right
    simp only [not_forall] at hall
    obtain ⟨s₀, hs₀, t₀, ht₀, hne⟩ := hall
    classical
    set P := (U \ {a, b}).filter fun t ↦ B t a * A t b * A b a = A t a * B b a * B t b with hPdef
    have hPsub : P ⊆ U \ {a, b} := Finset.filter_subset _ _
    have hmemP : ∀ t, t ∈ P ↔ t ∈ U \ {a, b} ∧
        B t a * A t b * A b a = A t a * B b a * B t b := fun t ↦ by rw [hPdef, Finset.mem_filter]
    -- a straight `s` and a non-straight `t` are separated
    have hcross : ∀ s ∈ P, ∀ t ∈ (U \ {a, b}) \ P, B s a * B t b ≠ B s b * B t a := by
      intro s hs t ht he
      rw [hmemP] at hs
      rw [Finset.mem_sdiff, hmemP] at ht
      exact ht.2 ⟨ht.1, straight_of_ratio_eq hB hA (hW s hs.1).2 (hA₂ s hs.1 t ht.1) hs.2 he⟩
    have hdist : ∀ s ∈ P, ∀ t ∈ (U \ {a, b}) \ P, s ≠ t := by
      rintro s hs t ht rfl
      exact (Finset.mem_sdiff.1 ht).2 hs
    -- `s₀` and `t₀` are one straight and one not
    have hex : P.Nonempty ∧ ((U \ {a, b}) \ P).Nonempty := by
      by_cases hs : B s₀ a * A s₀ b * A b a = A s₀ a * B b a * B s₀ b <;>
        by_cases ht : B t₀ a * A t₀ b * A b a = A t₀ a * B b a * B t₀ b
      · exact absurd (ratio_eq_of_straight hA hab (hW s₀ hs₀).2 (hW t₀ ht₀).2
          (hA₂ s₀ hs₀ t₀ ht₀) hs ht) hne
      · exact ⟨⟨s₀, (hmemP s₀).2 ⟨hs₀, hs⟩⟩,
          ⟨t₀, Finset.mem_sdiff.2 ⟨ht₀, fun h ↦ ht ((hmemP t₀).1 h).2⟩⟩⟩
      · exact ⟨⟨t₀, (hmemP t₀).2 ⟨ht₀, ht⟩⟩,
          ⟨s₀, Finset.mem_sdiff.2 ⟨hs₀, fun h ↦ hs ((hmemP s₀).1 h).2⟩⟩⟩
      · exact absurd (ratio_eq_of_flipped hA hab (hW s₀ hs₀).2 (hW t₀ ht₀).2
          (hA₁ s₀ hs₀ t₀ ht₀) ((hHL s₀ hs₀).resolve_left hs) ((hHL t₀ ht₀).resolve_left ht)) hne
    obtain ⟨hPne, ⟨q₀, hq₀⟩⟩ := hex
    refine ⟨P, hPsub, hPne, ⟨q₀, hq₀⟩, ?_, ?_⟩
    · refine hasCutIn_insert_of_cross hB hab haU hPsub hPne hq₀ hbU fun s hs t ht ↦ ?_
      have hs' := hPsub hs
      have ht' := (Finset.mem_sdiff.1 ht).1
      exact cross_of_baseCaseFour h4 hA h hab (hW s hs').1 (hW t ht').1 (hW s hs').2
        (hW t ht').2 (hdist s hs t ht) (hA₁ s hs' t ht') (hA₂ s hs' t ht') (hcross s hs t ht)
    · rw [Finset.pair_comm] at hPsub hq₀
      refine hasCutIn_insert_of_cross hB hab.symm hbU hPsub hPne hq₀ haU fun s hs t ht ↦ ?_
      rw [Finset.pair_comm] at ht
      have hs' := (Finset.pair_comm a b ▸ hPsub) hs
      have ht' := (Finset.mem_sdiff.1 ht).1
      exact cross_of_baseCaseFour h4 hA h hab.symm (hW s hs').2 (hW t ht').2 (hW s hs').1
        (hW t ht').1 (hdist s hs t ht) (by linear_combination (hA₁ s hs' t ht').symm)
        (by linear_combination (hA₂ s hs' t ht').symm)
        (fun he ↦ hcross s hs t ht (by linear_combination -he))

omit [Fintype n] in
/-- Lemma 2.8 for a principal submatrix without cuts (Loewy, or Hartfiel–Loewy for `n ≤ 3`). -/
theorem diagEquivalent_principalSubmatrix_of_not_hasCutIn (hL : LoewyNoCut.{u, v})
    (hA : A.OffDiagNeZero) (h : A.PrincipalMinorEquivalent B) {U : Finset n}
    (hU : ∀ Y, ¬ A.HasCutIn U Y) :
    DiagEquivalent (A.principalSubmatrix U) (B.principalSubmatrix U) :=
  diagEquivalent_of_forall_not_hasCut hL (hA.principalSubmatrix U).isIrred
    (fun _ hX ↦ hU _ (hasCut_principalSubmatrix_iff.1 hX)) (h.principalSubmatrix U)

omit [Fintype n] in
/-- A principal submatrix diagonally equivalent to one without cuts has no cuts. -/
theorem not_hasCutIn_of_diagEquivalent {U : Finset n}
    (hd : DiagEquivalent (A.principalSubmatrix U) (B.principalSubmatrix U))
    (hU : ∀ Y, ¬ A.HasCutIn U Y) (Y : Finset n) : ¬ B.HasCutIn U Y := by
  intro hY
  rw [hasCutIn_iff_hasCut_principalSubmatrix hY.1] at hY
  exact hU _ (hasCut_principalSubmatrix_iff.1 (hd.hasCut_iff.2 hY))

/-- **CGGR Lemma 3.6.** A minimal cut of `A` with at least three elements is a cut of every `B`
with the same principal minors. -/
theorem IsMinimalCut.hasCut_of_three_le (hL : LoewyNoCut.{u, v}) (h4 : BaseCaseFour.{u, v})
    (hA : A.OffDiagNeZero) (h : A.PrincipalMinorEquivalent B) {S : Finset n}
    (hS : A.IsMinimalCut S) (h3 : 3 ≤ S.card) : B.HasCut S := by
  have hB := hA.of_principalMinorEquivalent h
  -- `A[S + u]`, and hence `B[S + u]`, has no cut for `u ∉ S`
  have hnoB : ∀ u ∉ S, ∀ Y, ¬ B.HasCutIn (insert u S) Y := fun u hu ↦
    not_hasCutIn_of_diagEquivalent
      (diagEquivalent_principalSubmatrix_of_not_hasCutIn hL hA h (hS.not_hasCutIn_insert hA hu))
      (hS.not_hasCutIn_insert hA hu)
  obtain ⟨s, hs⟩ := hS.1.compl_nonempty
  rw [Finset.mem_compl] at hs
  -- for `t ∉ S + s`, `S` is a cut of `B[S + s + t]`
  have claim : ∀ t, t ∉ S → t ≠ s → B.HasCutIn (insert s (insert t S)) S := by
    intro t ht hts
    set V := insert s (insert t S) with hV
    have hinter : Sᶜ ∩ V = {s, t} := by
      ext x
      simp only [hV, Finset.mem_inter, Finset.mem_compl, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨hx, rfl | rfl | hx'⟩
        · exact .inl rfl
        · exact .inr rfl
        · exact absurd hx' hx
      · rintro (rfl | rfl)
        · exact ⟨hs, .inl rfl⟩
        · exact ⟨ht, .inr (.inl rfl)⟩
    have hsd : V \ Sᶜ = S := by
      ext x
      simp only [hV, Finset.mem_sdiff, Finset.mem_compl, Finset.mem_insert, not_not]
      exact ⟨fun h ↦ h.2, fun h ↦ ⟨.inr (.inr h), h⟩⟩
    have hsd' : V \ {s, t} = S := by
      ext x
      simp only [hV, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton, not_or]
      constructor
      · rintro ⟨rfl | rfl | hx, h₁, h₂⟩
        · exact absurd rfl h₁
        · exact absurd rfl h₂
        · exact hx
      · intro hx
        exact ⟨.inr (.inr hx), fun h ↦ hs (h ▸ hx), fun h ↦ ht (h ▸ hx)⟩
    have hAV : A.HasCutIn V {s, t} := by
      have := (hasCut_iff_hasCutIn.1 hS.1.compl).restrict (Finset.subset_univ V)
        (by rw [hinter, Finset.card_pair (Ne.symm hts)]) (by rw [hsd]; omega)
      rwa [hinter] at this
    rcases hAV.pairCut h4 hA h (Ne.symm hts) with hBV | ⟨P, hPsub, hPne, ⟨x, hx⟩, hPs, -⟩
    · have := hBV.compl
      rwa [hsd'] at this
    exfalso
    rw [hsd'] at hPsub hx
    obtain ⟨hxS, hxP⟩ := Finset.mem_sdiff.1 hx
    have hxs : x ≠ s := fun h ↦ hs (h ▸ hxS)
    have hxt : x ≠ t := fun h ↦ ht (h ▸ hxS)
    by_cases hP2 : 2 ≤ P.card
    · -- `P` is a cut of `B[S + t]`
      refine hnoB t ht _ (hPs.restrict (Finset.subset_insert _ _) ?_ ?_)
      · refine le_trans hP2 (Finset.card_le_card fun y hy ↦ ?_)
        exact Finset.mem_inter.2 ⟨Finset.mem_insert_of_mem hy,
          Finset.mem_insert_of_mem (hPsub hy)⟩
      · refine Finset.one_lt_card.2 ⟨t, ?_, x, ?_, Ne.symm hxt⟩
        · simp only [Finset.mem_sdiff, Finset.mem_insert, not_or]
          exact ⟨by simp, hts, fun h ↦ ht (hPsub h)⟩
        · simp only [Finset.mem_sdiff, Finset.mem_insert, not_or]
          exact ⟨.inr hxS, hxs, hxP⟩
    · -- `P` is a single vertex, and `S \ P` is a cut of `B[S + s]`
      have hP1 : P.card = 1 := by have := hPne.card_pos; omega
      obtain ⟨p₀, hp₀⟩ := hPne
      have hp₀S := hPsub hp₀
      refine hnoB s hs _ (hPs.compl.restrict
        (Finset.insert_subset_insert _ (Finset.subset_insert _ _)) ?_ ?_)
      · have hcard : (S \ P).card = S.card - P.card := Finset.card_sdiff_of_subset hPsub
        refine le_trans (by omega) (Finset.card_le_card (s := S \ P) fun y hy ↦ ?_)
        obtain ⟨hyS, hyP⟩ := Finset.mem_sdiff.1 hy
        simp only [hV, Finset.mem_inter, Finset.mem_sdiff, Finset.mem_insert, not_or]
        exact ⟨⟨.inr (.inr hyS), fun h ↦ hs (h ▸ hyS), hyP⟩, .inr hyS⟩
      · refine Finset.one_lt_card.2 ⟨s, ?_, p₀, ?_, fun h ↦ hs (h ▸ hp₀S)⟩
        · simp [hV]
        · simp only [hV, Finset.mem_sdiff, Finset.mem_insert, not_and, not_or, not_not]
          exact ⟨.inr hp₀S, fun _ _ ↦ hp₀⟩
  -- the claims glue to the cut `S` of `B`, with pivot column `s`
  obtain ⟨k₀, hk₀⟩ := hS.1.nonempty
  have hk₀s : k₀ ≠ s := fun h ↦ hs (h ▸ hk₀)
  have hmem : ∀ j, j ∉ S → j ∈ insert s (insert j S) \ S ∧ s ∈ insert s (insert j S) \ S :=
    fun j hj ↦ ⟨by simp [hj], by simp [hs]⟩
  have hc := hasCut_iff_rankOneOn.1 hS.1
  refine hasCut_iff_rankOneOn.2 ⟨hc.1, hc.2.1, rankOneOn_of_pivot (k₀ := k₀) (l₀ := s)
    (hB k₀ s hk₀s) fun i hi j hj ↦ ?_, rankOneOn_of_pivot (k₀ := k₀) (l₀ := s)
    (by simpa using hB s k₀ hk₀s.symm) fun i hi j hj ↦ ?_⟩ <;>
  · rw [Finset.mem_compl] at hj
    by_cases hjs : j = s
    · subst hjs
      ring
    first
    | exact (claim j hj hjs).2.2.2.1 i hi k₀ hk₀ j (hmem j hj).1 s (hmem j hj).2
    | exact (claim j hj hjs).2.2.2.2 i hi k₀ hk₀ j (hmem j hj).1 s (hmem j hj).2

/-- A minimal cut `S` of `A` is a cut of `B`, or of `ct_X(B)` for a cut `X` of `B` (CGGR
Lemmas 3.5 and 3.6, and Lemma 3.2(2) for `X = P + a`, `X ∆ (P + b) = {a, b}`). -/
theorem IsMinimalCut.exists_hasCut_cutTranspose (hL : LoewyNoCut.{u, v})
    (h4 : BaseCaseFour.{u, v}) (hA : A.OffDiagNeZero) (h : A.PrincipalMinorEquivalent B)
    {S : Finset n} (hS : A.IsMinimalCut S) :
    B.HasCut S ∨ ∃ (X : Finset n) (p q u v : n → 𝕂), B.HasCut X ∧
      B.IsCutFactorization X p q u v ∧ (B.cutTranspose X p q u v).HasCut S := by
  by_cases h3 : 3 ≤ S.card
  · exact .inl (hS.hasCut_of_three_le hL h4 hA h h3)
  have hS2 : S.card = 2 := by have := hS.1.1; omega
  obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.1 hS2
  rcases (hasCut_iff_hasCutIn.1 hS.1).pairCut h4 hA h hab with
    hB' | ⟨P, hPsub, ⟨p₀, hp₀⟩, ⟨q₀, hq₀⟩, hX₁, hX₂⟩
  · exact .inl (hasCut_iff_hasCutIn.2 hB')
  right
  have hB := hA.of_principalMinorEquivalent h
  have hX₁' := hasCut_iff_hasCutIn.2 hX₁
  have hX₂' := hasCut_iff_hasCutIn.2 hX₂
  obtain ⟨p, q, u, v, hf⟩ := hX₁'.exists_isCutFactorization
  refine ⟨insert a P, p, q, u, v, hX₁', hf, ?_⟩
  have haP : a ∉ P := fun h ↦ by simpa using hPsub h
  have hbP : b ∉ P := fun h ↦ by simpa using hPsub h
  have hp₀a : p₀ ≠ a := fun h ↦ haP (h ▸ hp₀)
  have hp₀b : p₀ ≠ b := fun h ↦ hbP (h ▸ hp₀)
  simp only [Finset.mem_sdiff, Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, not_or,
    true_and] at hq₀
  have key := hX₂'.cutTranspose_symmDiff hB hf ⟨a, by simp [haP, hab]⟩ ⟨p₀, by simp [hp₀]⟩
    ⟨b, by simp [hbP, Ne.symm hab]⟩ ⟨q₀, by simp [hq₀.1.1, hq₀.1.2, hq₀.2]⟩
  have hsd : symmDiff (insert b P) (insert a P) = {a, b} := by
    ext x
    simp only [Finset.mem_symmDiff, Finset.mem_insert, Finset.mem_singleton]
    by_cases hxa : x = a
    · subst hxa
      simp [hab, haP]
    by_cases hxb : x = b
    · subst hxb
      simp [Ne.symm hab, hbP]
    simp [hxa, hxb]
  rwa [hsd] at key

end BaseCaseFour

end Matrix
