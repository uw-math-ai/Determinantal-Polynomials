/-
Copyright (c) 2026 University of Washington Math AI Lab. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import DetPoly.Loewy.PairSwap

/-!
# The sets `S₁`, `S₂` and the case of two indices in `S₁`

Loewy (1986), equations (11), (12): for `P, Q ∈ Fⁿˣⁿ`,
`S₁(P, Q) = {i : Q(i) ~DS P(i)}` and `S₂(P, Q) = {i : Q(i)ᵀ ~DS P(i)}`, where `P(i)` deletes
row and column `i`. We write `InS₁ P Q i` and `InS₂ P Q i := InS₁ P Qᵀ i`.

* `diagSimilar_of_three` is Loewy's Lemma 5(a) (Hartfiel–Loewy, Lemma 1): with nonzero
  off-diagonal entries, three indices in `S₁` give `P ~DS Q`.
* `diagEquivalent_or_hasCut` replaces Loewy's Theorems 2 and 4: if `a, b ∈ S₁` and
  `c ∈ S₂ \ {a, b}`, then `P ~DE Q` or `P` has a cut. We rescale the columns of `P` to make it
  symmetric off row and column `c` and the pair `(a, b)`, observe that `Q` is then diagonally
  similar to the matrix obtained by exchanging the `(a, b)` and `(b, a)` entries, and apply the
  pair-swap theorem (`Matrix.Loewy.pairSwap`).
-/

@[expose] public section

namespace Matrix

namespace Loewy

open Finset

variable {K m : Type*} [Field K] [Fintype m] [DecidableEq m]

/-- `i ∈ S₁(P, Q)`: `P(i) ~DS Q(i)`, where `P(i)` deletes row and column `i`. -/
def InS₁ (P Q : Matrix m m K) (i : m) : Prop :=
  DiagSimilar (P.principalSubmatrix {i}ᶜ) (Q.principalSubmatrix {i}ᶜ)

/-- `i ∈ S₂(P, Q)`: `P(i) ~DS Q(i)ᵀ`. -/
def InS₂ (P Q : Matrix m m K) (i : m) : Prop := InS₁ P Qᵀ i

variable {P Q : Matrix m m K}

theorem InS₁.cycle_eq {i : m} (h : InS₁ P Q i) {x y z : m} (hx : x ≠ i) (hy : y ≠ i)
    (hz : z ≠ i) : P x y * P y z * P z x = Q x y * Q y z * Q z x :=
  DiagSimilar.cycle_eq h (by simpa using hx) (by simpa using hy) (by simpa using hz)

theorem InS₂.cycle_eq {i : m} (h : InS₂ P Q i) {x y z : m} (hx : x ≠ i) (hy : y ≠ i)
    (hz : z ≠ i) : P x y * P y z * P z x = Q x z * Q z y * Q y x := by
  have := InS₁.cycle_eq h hx hy hz
  simp only [transpose_apply] at this
  rw [this]
  ring

/-- Right multiplication by a diagonal matrix preserves principal minor equivalence. -/
theorem PrincipalMinorEquivalent.mul_diagonal' {A B : Matrix m m K}
    (h : A.PrincipalMinorEquivalent B) (d : m → K) :
    (A * diagonal d).PrincipalMinorEquivalent (B * diagonal d) := by
  intro S
  have hS (M : Matrix m m K) : (M * diagonal d).principalSubmatrix S =
      M.principalSubmatrix S * diagonal (fun i : S ↦ d i) := by
    ext i j
    simp [mul_diagonal]
  rw [hS, hS, det_mul, det_mul, h S]

/-- **Loewy, Lemma 5(a)** (Hartfiel–Loewy 1984, Lemma 1). If `P` has nonzero off-diagonal entries,
`P ~PME Q`, and three distinct indices lie in `S₁(P, Q)`, then `P ~DS Q`. Every 3-cycle avoids
one of the three indices, except the 3-cycle on the three indices themselves, which is a product
of 3-cycles through a fourth index divided by 2-cycles. -/
theorem diagSimilar_of_three (hP : P.OffDiagNeZero) (h : P.PrincipalMinorEquivalent Q)
    {a b c d : m} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) (hda : d ≠ a) (hdb : d ≠ b)
    (hdc : d ≠ c) (ha : InS₁ P Q a) (hb : InS₁ P Q b) (hc : InS₁ P Q c) : DiagSimilar P Q := by
  rw [hP.diagSimilar_iff a]
  refine ⟨h.diag_eq, h.mul_eq, fun i j ↦ ?_⟩
  by_cases hdeg : i = a ∨ j = a ∨ i = j
  · exact h.cycle_eq_of_degenerate hdeg
  push Not at hdeg
  obtain ⟨hia, hja, hij⟩ := hdeg
  by_cases hbij : i ≠ b ∧ j ≠ b
  · exact hb.cycle_eq hab hbij.1 hbij.2
  by_cases hcij : i ≠ c ∧ j ≠ c
  · exact hc.cycle_eq hac hcij.1 hcij.2
  -- `{i, j} = {b, c}`: go through `d`.
  simp only [not_and_or, ne_eq, not_not] at hbij hcij
  have hij' : (i = b ∧ j = c) ∨ (i = c ∧ j = b) := by
    rcases hbij with hb' | hb' <;> rcases hcij with hc' | hc'
    · exact absurd (hb'.symm.trans hc') hbc
    · exact .inl ⟨hb', hc'⟩
    · exact .inr ⟨hc', hb'⟩
    · exact absurd (hb'.symm.trans hc') hbc
  have hi : InS₁ P Q i := by rcases hij' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption
  have hj : InS₁ P Q j := by rcases hij' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption
  have hdi : d ≠ i := by rcases hij' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption
  have hdj : d ≠ j := by rcases hij' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption
  have t₁ := hj.cycle_eq (x := a) (y := i) (z := d) (Ne.symm hja) hij hdj
  have t₂ := ha.cycle_eq (x := i) (y := j) (z := d) hia hja hda
  have t₃ := hi.cycle_eq (x := j) (y := a) (z := d) (Ne.symm hij) (Ne.symm hia) hdi
  have hN : P i d * P d i * (P j d * P d j) * (P a d * P d a) ≠ 0 := by
    have := hP i d (Ne.symm hdi); have := hP d i hdi; have := hP j d (Ne.symm hdj)
    have := hP d j hdj; have := hP a d (Ne.symm hda); have := hP d a hda
    positivity
  apply mul_right_cancel₀ hN
  linear_combination (P i j * P j d * P d i) * (P j a * P a d * P d j) * t₁ +
    (Q a i * Q i d * Q d a) * (P j a * P a d * P d j) * t₂ +
    (Q a i * Q i d * Q d a) * (Q i j * Q j d * Q d i) * t₃ -
    (Q a i * Q i j * Q j a) * ((Q j d * Q d j) * (Q a d * Q d a) * h.mul_eq i d +
      (P i d * P d i) * (Q a d * Q d a) * h.mul_eq j d +
      (P i d * P d i) * (P j d * P d j) * h.mul_eq a d)

/-! ### Two indices in `S₁` and one in `S₂` -/

section TwoOne

variable (P) in
/-- The column scaling `λ` making `P · diag(λ)` symmetric at every pair through `r`. -/
def colScale (r : m) : m → K := fun k ↦ if k = r then 1 else P k r / P r k

omit [Fintype m] in
theorem colScale_ne_zero (hP : P.OffDiagNeZero) (r k : m) : colScale P r k ≠ 0 := by
  by_cases hk : k = r
  · simp [colScale, hk]
  · simp only [colScale, hk, ite_false]
    exact div_ne_zero (hP k r hk) (hP r k (Ne.symm hk))

/-- If `a, b ∈ S₁` and `c ∈ S₂`, every 3-cycle of `P` avoiding `c` and not containing both `a`
and `b` has equal products in both orientations. -/
theorem cycle_symm_of_S₁_S₂ {a b c r : m} (hab : a ≠ b) (hra : r ≠ a) (hrb : r ≠ b)
    (hrc : r ≠ c) (ha : InS₁ P Q a) (hb : InS₁ P Q b) (hc : InS₂ P Q c) {i j : m} (hi : i ≠ c)
    (hj : j ≠ c) (h₁ : ¬ (i = a ∧ j = b)) (h₂ : ¬ (i = b ∧ j = a)) :
    P r i * P i j * P j r = P r j * P j i * P i r := by
  by_cases hdeg : i = r ∨ j = r ∨ i = j
  · rcases hdeg with rfl | rfl | rfl <;> ring
  push Not at hdeg
  obtain ⟨hir, hjr, hij⟩ := hdeg
  have e₁ := hc.cycle_eq (x := r) (y := i) (z := j) hrc hi hj
  have e₂ : P r j * P j i * P i r = Q r j * Q j i * Q i r := by
    by_cases hai : i ≠ a ∧ j ≠ a
    · exact ha.cycle_eq hra hai.2 hai.1
    · have : i ≠ b ∧ j ≠ b := by
        constructor <;> intro h' <;> subst h' <;> grind
      exact hb.cycle_eq hrb this.2 this.1
  rw [e₁, e₂]

/-- The scaled matrix `S = P · diag(λ)` is symmetric off row and column `c` and the pair
`(a, b)`. -/
theorem symmOff_colScale (hP : P.OffDiagNeZero) {a b c r : m} (hab : a ≠ b) (hra : r ≠ a)
    (hrb : r ≠ b) (hrc : r ≠ c) (ha : InS₁ P Q a) (hb : InS₁ P Q b) (hc : InS₂ P Q c) :
    SymmOff (of fun i j ↦ P i j * colScale P r j) a b c := by
  intro i j hi hj h₁ h₂
  simp only [of_apply, colScale]
  by_cases hir : i = r
  · subst hir
    by_cases hjr : j = i
    · subst hjr; ring
    simp only [hjr, ite_false, ite_true]
    field_simp [hP i j (Ne.symm hjr)]
  by_cases hjr : j = r
  · subst hjr
    simp only [hir, ite_false, ite_true]
    field_simp [hP j i (Ne.symm hir)]
  simp only [hir, hjr, ite_false]
  have := cycle_symm_of_S₁_S₂ hab hra hrb hrc ha hb hc hi hj h₁ h₂
  field_simp [hP r i (Ne.symm hir), hP r j (Ne.symm hjr)]
  linear_combination this

variable (P) in
/-- `swap(S) · diag(λ)⁻¹` for `S = P · diag(λ)`: the matrix `P` with the entries at `(a, b)`
and `(b, a)` replaced by `P b a λₐ / λ_b` and `P a b λ_b / λₐ`. -/
def swapScaled (a b r : m) : Matrix m m K :=
  of fun i j ↦ swapPair (of fun i j ↦ P i j * colScale P r j) a b i j / colScale P r j

omit [Fintype m] in
theorem swapScaled_apply_of_ne (hP : P.OffDiagNeZero) {a b r i j : m} (h₁ : ¬ (i = a ∧ j = b))
    (h₂ : ¬ (i = b ∧ j = a)) : swapScaled P a b r i j = P i j := by
  simp only [swapScaled, of_apply, swapPair_apply_of_ne h₁ h₂]
  field_simp [colScale_ne_zero hP r j]

omit [Fintype m] in
theorem swapScaled_apply_left (a b r : m) :
    swapScaled P a b r a b = P b a * colScale P r a / colScale P r b := by
  simp [swapScaled, swapPair_apply_left]

omit [Fintype m] in
theorem swapScaled_apply_right {a b : m} (hab : a ≠ b) (r : m) :
    swapScaled P a b r b a = P a b * colScale P r b / colScale P r a := by
  simp [swapScaled, swapPair_apply_right _ hab]

/-- `Q` is diagonally similar to `swapScaled P a b r`: their diagonals, 2-cycles and 3-cycles
through `r` agree. -/
theorem diagSimilar_swapScaled (hP : P.OffDiagNeZero) (h : P.PrincipalMinorEquivalent Q)
    {a b c r : m} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) (hra : r ≠ a) (hrb : r ≠ b)
    (hrc : r ≠ c) (ha : InS₁ P Q a) (hb : InS₁ P Q b) (hc : InS₂ P Q c) :
    DiagSimilar (swapScaled P a b r) Q := by
  have hl := colScale_ne_zero hP r
  have hla : colScale P r a = P a r / P r a := by simp [colScale, Ne.symm hra]
  have hlb : colScale P r b = P b r / P r b := by simp [colScale, Ne.symm hrb]
  have hd : (swapScaled P a b r).OffDiagNeZero := by
    intro i j hij
    by_cases h₁ : i = a ∧ j = b
    · obtain ⟨rfl, rfl⟩ := h₁
      rw [swapScaled_apply_left]
      exact div_ne_zero (mul_ne_zero (hP _ _ (Ne.symm hij)) (hl _)) (hl _)
    by_cases h₂ : i = b ∧ j = a
    · obtain ⟨rfl, rfl⟩ := h₂
      rw [swapScaled_apply_right hab]
      exact div_ne_zero (mul_ne_zero (hP _ _ (Ne.symm hij)) (hl _)) (hl _)
    rw [swapScaled_apply_of_ne hP h₁ h₂]
    exact hP i j hij
  have er (i : m) : swapScaled P a b r r i = P r i :=
    swapScaled_apply_of_ne hP (fun h' ↦ hra h'.1) (fun h' ↦ hrb h'.1)
  have er' (i : m) : swapScaled P a b r i r = P i r :=
    swapScaled_apply_of_ne hP (fun h' ↦ hrb h'.2) (fun h' ↦ hra h'.2)
  rw [hd.diagSimilar_iff r]
  refine ⟨fun i ↦ ?_, fun i j ↦ ?_, fun i j ↦ ?_⟩
  · rw [swapScaled_apply_of_ne hP (fun h' ↦ hab (h'.1.symm.trans h'.2))
      (fun h' ↦ hab (h'.2.symm.trans h'.1))]
    exact h.diag_eq i
  · by_cases h₁ : i = a ∧ j = b
    · obtain ⟨rfl, rfl⟩ := h₁
      rw [swapScaled_apply_left, swapScaled_apply_right hab, ← h.mul_eq]
      field_simp [hl i, hl j]
    by_cases h₂ : i = b ∧ j = a
    · obtain ⟨rfl, rfl⟩ := h₂
      rw [swapScaled_apply_left, swapScaled_apply_right hab, ← h.mul_eq]
      field_simp [hl i, hl j]
    rw [swapScaled_apply_of_ne hP h₁ h₂,
      swapScaled_apply_of_ne hP (fun h' ↦ h₂ ⟨h'.2, h'.1⟩) (fun h' ↦ h₁ ⟨h'.2, h'.1⟩)]
    exact h.mul_eq i j
  · rw [er, er']
    by_cases h₁ : i = a ∧ j = b
    · obtain ⟨rfl, rfl⟩ := h₁
      rw [swapScaled_apply_left, hla, hlb]
      have e := hc.cycle_eq (x := r) (y := j) (z := i) hrc (by grind) (by grind)
      field_simp [hP i r (Ne.symm hra), hP r i hra, hP j r (Ne.symm hrb), hP r j hrb]
      linear_combination e
    by_cases h₂ : i = b ∧ j = a
    · obtain ⟨rfl, rfl⟩ := h₂
      rw [swapScaled_apply_right hab, hla, hlb]
      have e := hc.cycle_eq (x := r) (y := j) (z := i) hrc (by grind) (by grind)
      field_simp [hP i r (Ne.symm hrb), hP r i hrb, hP j r (Ne.symm hra), hP r j hra]
      linear_combination e
    rw [swapScaled_apply_of_ne hP h₁ h₂]
    by_cases hdeg : i = r ∨ j = r ∨ i = j
    · exact h.cycle_eq_of_degenerate hdeg
    push Not at hdeg
    by_cases hai : i ≠ a ∧ j ≠ a
    · exact ha.cycle_eq hra hai.1 hai.2
    · have : i ≠ b ∧ j ≠ b := by
        constructor <;> intro h' <;> subst h' <;> grind
      exact hb.cycle_eq hrb this.1 this.2

/-- **Replacement for Loewy's Theorems 2 and 4.** Let `P` have nonzero off-diagonal entries,
`P ~PME Q`, `a, b ∈ S₁(P, Q)` and `c ∈ S₂(P, Q)` with `c ∉ {a, b}`, and let `r` be a fourth
index. Then `P ~DE Q`, or `P` has a cut `{a, b} ∪ φ`. -/
theorem diagEquivalent_or_hasCut (hP : P.OffDiagNeZero) (h : P.PrincipalMinorEquivalent Q)
    {a b c r : m} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) (hra : r ≠ a) (hrb : r ≠ b)
    (hrc : r ≠ c) (ha : InS₁ P Q a) (hb : InS₁ P Q b) (hc : InS₂ P Q c) :
    DiagEquivalent P Q ∨ ∃ X : Finset m, P.HasCut X := by
  have hl := colScale_ne_zero hP r
  set S : Matrix m m K := of fun i j ↦ P i j * colScale P r j with hS_def
  have hsym : SymmOff S a b c := symmOff_colScale hP hab hra hrb hrc ha hb hc
  have hQ' := diagSimilar_swapScaled hP h hab hac hbc hra hrb hrc ha hb hc
  have hSP : S = P * diagonal (colScale P r) := by
    ext i j
    simp [S, mul_diagonal]
  have hSQ : swapPair S a b = swapScaled P a b r * diagonal (colScale P r) := by
    ext i j
    simp only [swapScaled, mul_diagonal, of_apply]
    field_simp [hl j]
    rfl
  have hpme : S.PrincipalMinorEquivalent (swapPair S a b) := by
    rw [hSQ, hSP]
    exact PrincipalMinorEquivalent.mul_diagonal' (h.trans hQ'.symm.principalMinorEquivalent) _
  by_cases hne : S a b = S b a
  · -- the swap does nothing
    left; left
    have hSab : P a b * colScale P r b = P b a * colScale P r a := hne
    have : swapScaled P a b r = P := by
      ext i j
      by_cases h₁ : i = a ∧ j = b
      · obtain ⟨rfl, rfl⟩ := h₁
        rw [swapScaled_apply_left]
        field_simp [hl j]
        linear_combination -hSab
      by_cases h₂ : i = b ∧ j = a
      · obtain ⟨rfl, rfl⟩ := h₂
        rw [swapScaled_apply_right hab]
        field_simp [hl j]
        linear_combination hSab
      exact swapScaled_apply_of_ne hP h₁ h₂
    rw [this] at hQ'
    exact hQ'
  obtain ⟨φ, hφR, hφ⟩ := pairSwap hab hac hbc (univ \ {a, b, c}) S (by simp) (by simp)
    (by simp) hsym hne hpme
  set ψ := (univ \ {a, b, c}) \ φ with hψ
  have hout : ∀ j ∉ insert a (insert b φ), j = c ∨ j ∈ ψ := by
    intro j hj
    simp only [mem_insert, not_or] at hj
    by_cases hjc : j = c
    · exact .inl hjc
    · right
      simp [ψ, mem_sdiff, hj.1, hj.2.1, hj.2.2, hjc]
  have hX : ∀ i ∈ insert a (insert b φ), i ≠ c := by
    intro i hi
    simp only [mem_insert] at hi
    rcases hi with rfl | rfl | hi
    · exact hac
    · exact hbc
    · rintro rfl
      simpa using hφR hi
  rcases ψ.eq_empty_or_nonempty with hψe | ⟨j₀, hj₀⟩
  · -- `ψ = ∅`: row `c` and column `c` of `S` are proportional, and `Q ~DS Pᵀ`.
    left; right
    have hall : ∀ i, i ≠ c → i ∈ insert a (insert b φ) := by
      intro i hic
      by_contra hi
      rcases hout i hi with h' | h'
      · exact hic h'
      · rw [hψe] at h'
        simp at h'
    have hrank : ∀ i, i ≠ c → S i c * S c a = S c i * S a c := by
      intro i hic
      exact hφ i (mem_coe.2 (hall i hic)) a (by simp) (some c)
        (fun j hj ↦ by cases hj; exact .inl rfl) none (fun j hj ↦ by cases hj)
    have hSca : S c a ≠ 0 := mul_ne_zero (hP c a (Ne.symm hac)) (hl a)
    have hSac : S a c ≠ 0 := mul_ne_zero (hP a c hac) (hl c)
    set e : m → K := fun k ↦ if k = c then colScale P r c * S c a / S a c else colScale P r k
      with he_def
    have he : ∀ k, e k ≠ 0 := by
      intro k
      by_cases hk : k = c
      · simp only [e, hk, ite_true]
        exact div_ne_zero (mul_ne_zero (hl c) hSca) hSac
      · simp only [e, hk, ite_false]
        exact hl k
    have hT : DiagSimilar (swapScaled P a b r) Pᵀ := by
      rw [diagSimilar_iff_forall_apply]
      refine ⟨fun k ↦ Units.mk0 (e k) (he k), fun i j ↦ ?_⟩
      simp only [Units.val_inv_eq_inv_val, Units.val_mk0, transpose_apply]
      have hec : e c = colScale P r c * (P c a * colScale P r a) /
          (P a c * colScale P r c) := by simp [e, S]
      have hek : ∀ k, k ≠ c → e k = colScale P r k := fun k hk ↦ by simp [e, hk]
      have hca := hP c a (Ne.symm hac)
      have hac' := hP a c hac
      have hlc := hl c
      have hla := hl a
      by_cases hic : i = c
      · rw [hic, swapScaled_apply_of_ne hP (fun h' ↦ hac h'.1.symm) (fun h' ↦ hbc h'.1.symm)]
        by_cases hjc : j = c
        · rw [hjc]
          field_simp [he c]
        · have := hrank j hjc
          simp only [S, of_apply] at this
          have this' : P j c * (P c a * colScale P r a) = P c j * colScale P r j * P a c := by
            apply mul_left_cancel₀ hlc
            linear_combination this
          rw [hec, hek j hjc]
          have hlj := hl j
          field_simp
          linear_combination -this'
      · by_cases hjc : j = c
        · rw [hjc, swapScaled_apply_of_ne hP (fun h' ↦ hbc h'.2.symm) (fun h' ↦ hac h'.2.symm)]
          have := hrank i hic
          simp only [S, of_apply] at this
          have this' : P i c * (P c a * colScale P r a) = P c i * colScale P r i * P a c := by
            apply mul_left_cancel₀ hlc
            linear_combination this
          rw [hec, hek i hic]
          have hli := hl i
          field_simp
          linear_combination this'
        · rw [hek i hic, hek j hjc]
          by_cases h₁ : i = a ∧ j = b
          · rw [h₁.1, h₁.2, swapScaled_apply_left]
            field_simp [hl b]
          by_cases h₂ : i = b ∧ j = a
          · rw [h₂.1, h₂.2, swapScaled_apply_right hab]
            field_simp [hl a]
          rw [swapScaled_apply_of_ne hP h₁ h₂]
          have := hsym i j hic hjc h₁ h₂
          simp only [S, of_apply] at this
          field_simp [hl j]
          linear_combination this
    have := (hQ'.symm.trans hT).transpose
    rw [transpose_transpose] at this
    exact this.symm
  · -- `ψ ≠ ∅`: `{a, b} ∪ φ` is a cut.
    right
    refine ⟨insert a (insert b φ), ?_⟩
    have hψmem : ∀ j ∈ ψ, j ≠ c ∧ j ∉ insert a (insert b φ) := by
      intro j hj
      simp only [ψ, mem_sdiff, mem_univ, mem_insert, mem_singleton, true_and, not_or] at hj
      simp only [mem_insert, not_or]
      exact ⟨hj.1.2.2, hj.1.1, hj.1.2.1, hj.2⟩
    have hsome : ∀ j ∉ insert a (insert b φ), some j ∈ colSet c ψ := by
      intro j hj j' hj'
      cases hj'
      exact hout j hj
    let oc : m → Option m := fun j ↦ if j = c then none else some j
    have hoc : ∀ j ∉ insert a (insert b φ), oc j ∈ colSet c ψ := by
      intro j hj j' hj'
      by_cases hjc : j = c
      · simp [oc, hjc] at hj'
      · simp only [oc, hjc, ite_false, Option.some.injEq] at hj'
        subst hj'
        exact hout j hj
    have hbwd : ∀ i ∈ insert a (insert b φ), ∀ j ∉ insert a (insert b φ),
        colv S c (oc j) i = S j i := by
      intro i hi j hj
      by_cases hjc : j = c
      · simp [oc, hjc, colv]
      · simp only [oc, hjc, ite_false, colv]
        simp only [mem_insert, not_or] at hj
        exact hsym i j (hX i hi) hjc (fun h' ↦ hj.2.1 h'.2) (fun h' ↦ hj.1 h'.2)
    rw [hasCut_iff_cross]
    refine ⟨one_lt_card.2 ⟨a, by simp, b, by simp, hab⟩, ?_, ?_, ?_⟩
    · refine one_lt_card.2 ⟨c, ?_, j₀, ?_, (hψmem j₀ hj₀).1.symm⟩
      · rw [mem_compl]
        exact fun h' ↦ hX c h' rfl
      · rw [mem_compl]
        exact (hψmem j₀ hj₀).2
    · intro i hi k hk j hj l' hl'
      have := hφ i (mem_coe.2 hi) k (mem_coe.2 hk) (some j) (hsome j hj) (some l') (hsome l' hl')
      simp only [colv, S, of_apply] at this
      apply mul_right_cancel₀ (mul_ne_zero (hl j) (hl l'))
      linear_combination this
    · intro i hi k hk j hj l' hl'
      have := hφ i (mem_coe.2 hi) k (mem_coe.2 hk) (oc j) (hoc j hj) (oc l') (hoc l' hl')
      simp only at this
      rw [hbwd i hi j hj, hbwd k hk l' hl', hbwd i hi l' hl', hbwd k hk j hj] at this
      simp only [S, of_apply] at this
      apply mul_right_cancel₀ (mul_ne_zero (hl i) (hl k))
      linear_combination this

end TwoOne

end Loewy

end Matrix
