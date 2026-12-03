/-
Copyright (c) 2026 University of Washington Math AI Lab. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import DetPoly.CGGR.Hypotheses
public import DetPoly.CGGR.PrincipalMinors

/-!
# Matrices with nonzero off-diagonal entries (CGGR, step 2)

After the reduction of `CGGR.GenericDiagonal`, every matrix in CGGR Section 3 has nonzero
off-diagonal entries. There, cuts and diagonal similarity are equations between entries, so the
lemmas of Section 3 become identities for `field_simp` and `ring`:

* `hasCut_iff_cross`: a cut is a set whose cross blocks have vanishing `2 × 2` minors (this holds
  for every matrix), from `rank_le_one_iff_mul_eq_mul`.
* `OffDiagNeZero.diagSimilar_iff`: diagonal similarity is equality of the diagonals, of the
  2-cycle products, and of the 3-cycle products through a base vertex.
* `diagEquivalent_of_forall_not_hasCut`: CGGR Lemma 2.8. The case `n ≤ 3` (Hartfiel–Loewy) is
  `diagEquivalent_of_card_le_three`; the case `n ≥ 4` is `LoewyNoCut`.

## The case `n ≤ 3`

The `1 × 1` and `2 × 2` principal minors fix the diagonal and the 2-cycle products. For `n = 3`,
the determinant and these fix the sum and the product of the two oriented 3-cycle products, so
after replacing `B` by `Bᵀ` if necessary every oriented 3-cycle product of `A` is that of `B`.
`diagSimilar_of_cycles` then builds the diagonal scaling, allowing zero entries: either some row
`r` of `A` has no zero off the diagonal (scale by `dᵢ = Bᵣᵢ / Aᵣᵢ`), or `A` is a directed
3-cycle (scale along the cycle). Irreducibility enters through
`IsIrred.ne_zero_or_of_card_le_three`: every index reaches every other in at most two steps.
-/

@[expose] public section

namespace Matrix

section

variable {R 𝕂 n : Type*} [Fintype n] [DecidableEq n]

omit [Fintype n] [DecidableEq n] in
/-- A matrix with nonzero off-diagonal entries is irreducible. -/
theorem OffDiagNeZero.isIrred [Finite n] [Zero R] {A : Matrix n n R} (h : A.OffDiagNeZero) :
    A.IsIrred := by
  by_contra hred
  obtain ⟨S, ⟨j, hj⟩, ⟨i, hi⟩, hS⟩ := isReducible_iff_exists_set.1 hred
  exact h i j (fun hij ↦ hi (hij ▸ hj)) (hS i hi j hj)

variable [Field 𝕂] {A B : Matrix n n 𝕂}

omit [Fintype n] [DecidableEq n] in
/-- A matrix has rank at most one iff all its `2 × 2` minors vanish. -/
theorem rank_le_one_iff_mul_eq_mul {m p : Type*} [Fintype p] (M : Matrix m p 𝕂) :
    M.rank ≤ 1 ↔ ∀ i k j l, M i j * M k l = M i l * M k j := by
  rw [rank_le_one_iff_eq_vecMulVec]
  constructor
  · rintro ⟨a, b, rfl⟩ i k j l
    simp only [vecMulVec_apply]
    ring
  · intro h
    by_cases h0 : ∃ i j, M i j ≠ 0
    · obtain ⟨i₀, j₀, hM⟩ := h0
      refine ⟨fun i ↦ M i j₀ / M i₀ j₀, fun j ↦ M i₀ j, ?_⟩
      ext i j
      rw [vecMulVec_apply, div_mul_eq_mul_div, eq_div_iff hM]
      exact h i i₀ j j₀
    · simp only [not_exists, not_not] at h0
      exact ⟨0, 0, by ext i j; simp [h0]⟩

/-- Cuts in terms of entries: the cross blocks have rank at most one iff their `2 × 2` minors
vanish. -/
theorem hasCut_iff_cross {X : Finset n} :
    A.HasCut X ↔ 2 ≤ X.card ∧ 2 ≤ Xᶜ.card ∧
      (∀ i ∈ X, ∀ k ∈ X, ∀ j ∉ X, ∀ l ∉ X, A i j * A k l = A i l * A k j) ∧
      (∀ i ∈ X, ∀ k ∈ X, ∀ j ∉ X, ∀ l ∉ X, A j i * A l k = A j k * A l i) := by
  rw [HasCut, rank_le_one_iff_mul_eq_mul, rank_le_one_iff_mul_eq_mul]
  refine and_congr_right' (and_congr_right' (and_congr ?_ ⟨fun h i hi k hk j hj l hl ↦ ?_, ?_⟩))
  · simp only [finsetSubmatrix, submatrix_apply, Subtype.forall, Finset.mem_compl]
  · exact h ⟨j, Finset.mem_compl.2 hj⟩ ⟨l, Finset.mem_compl.2 hl⟩ ⟨i, hi⟩ ⟨k, hk⟩
  · rintro h ⟨j, hj⟩ ⟨l, hl⟩ ⟨i, hi⟩ ⟨k, hk⟩
    exact h i hi k hk j (Finset.mem_compl.1 hj) l (Finset.mem_compl.1 hl)

/-- Diagonal similarity in terms of cycle products, for nonzero off-diagonal entries. For `⇐`,
take `dᵣ = 1` and `dᵢ = Bᵣᵢ / Aᵣᵢ`. -/
theorem OffDiagNeZero.diagSimilar_iff (hA : A.OffDiagNeZero) (r : n) :
    DiagSimilar A B ↔ (∀ i, A i i = B i i) ∧ (∀ i j, A i j * A j i = B i j * B j i) ∧
      ∀ i j, A r i * A i j * A j r = B r i * B i j * B j r := by
  rw [diagSimilar_iff_forall_apply]
  constructor
  · rintro ⟨d, hd⟩
    have hd0 (i : n) : (d i : 𝕂) ≠ 0 := (d i).ne_zero
    refine ⟨fun i ↦ ?_, fun i j ↦ ?_, fun i j ↦ ?_⟩ <;>
      simp only [hd, Units.val_inv_eq_inv_val] <;> field_simp
  · rintro ⟨h1, h2, h3⟩
    have hB (i j : n) (hij : i ≠ j) : B i j ≠ 0 := fun h0 ↦
      mul_ne_zero (hA i j hij) (hA j i hij.symm) (by rw [h2, h0, zero_mul])
    let d : n → 𝕂 := fun i ↦ if i = r then 1 else B r i / A r i
    have hd (i : n) : d i ≠ 0 := by
      by_cases hi : i = r
      · simp [d, hi]
      · simp only [d, hi, ↓reduceIte]
        exact div_ne_zero (hB r i (Ne.symm hi)) (hA r i (Ne.symm hi))
    refine ⟨fun i ↦ Units.mk0 (d i) (hd i), fun i j ↦ ?_⟩
    simp only [Units.val_inv_eq_inv_val, Units.val_mk0]
    rcases eq_or_ne i j with rfl | hij
    · rw [h1]
      field_simp [hd i]
    rcases eq_or_ne i r with rfl | hir
    · simp only [d, hij.symm, ↓reduceIte, one_mul, inv_div]
      field_simp [hB i j hij, hA i j hij]
    rcases eq_or_ne j r with rfl | hjr
    · simp only [d, hij, ↓reduceIte, inv_one, mul_one]
      rw [div_mul_eq_mul_div, eq_div_iff (hA j i hij.symm)]
      linear_combination h2 j i
    simp only [d, hir, hjr, ↓reduceIte, inv_div]
    field_simp [hA r i (Ne.symm hir), hB r j (Ne.symm hjr)]
    apply mul_right_cancel₀ (hA j r hjr)
    linear_combination B r j * h3 i j - B r i * B i j * h2 r j

end

/-! ### At most three indices -/

section CardLeThree

variable {R 𝕂 n : Type*} [Fintype n] [DecidableEq n]

omit [DecidableEq n] in
/-- With at most three indices, three distinct ones exhaust the type. -/
theorem eq_or_eq_or_eq_of_card_le_three (hn : Fintype.card n ≤ 3) {x y z : n} (hxy : x ≠ y)
    (hxz : x ≠ z) (hyz : y ≠ z) (w : n) : w = x ∨ w = y ∨ w = z := by
  classical
  by_contra! h
  have h4 : ({w, x, y, z} : Finset n).card = 4 := by
    rw [Finset.card_insert_of_notMem (by simp [h.1, h.2.1, h.2.2]),
      Finset.card_insert_of_notMem (by simp [hxy, hxz]), Finset.card_pair hyz]
  have := Finset.card_le_univ ({w, x, y, z} : Finset n)
  omega

omit [DecidableEq n] in
/-- With at most two indices, there are no three distinct ones. -/
theorem not_distinct_three_of_card_le_two (hn : Fintype.card n ≤ 2) {x y z : n} (hxy : x ≠ y)
    (hxz : x ≠ z) (hyz : y ≠ z) : False := by
  classical
  have h3 : ({x, y, z} : Finset n).card = 3 := by
    rw [Finset.card_insert_of_notMem (by simp [hxy, hxz]), Finset.card_pair hyz]
  have := Finset.card_le_univ ({x, y, z} : Finset n)
  omega

omit [DecidableEq n] in
/-- In an irreducible matrix with at most three indices, every index reaches every other one in
at most two steps. -/
theorem IsIrred.ne_zero_or_of_card_le_three [Zero R] {A : Matrix n n R} (hA : A.IsIrred)
    (hn : Fintype.card n ≤ 3) {i j : n} (hij : i ≠ j) :
    A i j ≠ 0 ∨ ∃ k, k ≠ i ∧ k ≠ j ∧ A i k ≠ 0 ∧ A k j ≠ 0 := by
  classical
  by_contra! h
  obtain ⟨hA0, hk⟩ := h
  by_cases hex : ∃ k, k ≠ i ∧ k ≠ j ∧ A i k ≠ 0
  · -- the third index `k` does not enter `j` either, so nothing enters `{j}`
    obtain ⟨k, hki, hkj, hik⟩ := hex
    refine isReducible_iff_exists_finset.2
      ⟨{j}, Finset.singleton_nonempty j, fun hu ↦ ?_, fun x hx y hy ↦ ?_⟩ hA
    · have hi : i ∈ ({j} : Finset n) := hu ▸ Finset.mem_univ i
      simp [hij] at hi
    · rw [Finset.mem_singleton] at hx hy
      subst hy
      rcases eq_or_eq_or_eq_of_card_le_three hn hij hki.symm hkj.symm x with rfl | rfl | rfl
      · exact hA0
      · exact absurd rfl hx
      · exact hk x hki hkj hik
  · -- `i` has no outgoing edge
    simp only [not_exists, not_and, not_not] at hex
    refine isReducible_iff_exists_finset.2
      ⟨{i}ᶜ, ⟨j, by simp [hij.symm]⟩, fun hu ↦ ?_, fun x hx y hy ↦ ?_⟩ hA
    · have hi : i ∈ ({i}ᶜ : Finset n) := hu ▸ Finset.mem_univ i
      simp at hi
    · simp only [Finset.mem_compl, Finset.mem_singleton, not_not] at hx hy
      subst hx
      by_cases hyj : y = j
      · subst hyj
        exact hA0
      · exact hex y hy hyj

omit [Fintype n] in
/-- A `1 × 1` principal minor is a diagonal entry. -/
theorem det_principalSubmatrix_singleton [CommRing R] (A : Matrix n n R) (i : n) :
    (A.principalSubmatrix {i}).det = A i i :=
  det_eq_elem_of_card_eq_one (A := A.principalSubmatrix {i}) (by simp)
    ⟨i, Finset.mem_singleton_self i⟩

omit [Fintype n] in
/-- A `2 × 2` principal minor. -/
theorem det_principalSubmatrix_pair [CommRing R] (A : Matrix n n R) {i j : n} (hij : i ≠ j) :
    (A.principalSubmatrix {i, j}).det = A i i * A j j - A i j * A j i := by
  let f : Fin 2 → ({i, j} : Finset n) :=
    ![(⟨i, by simp⟩ : ({i, j} : Finset n)), (⟨j, by simp⟩ : ({i, j} : Finset n))]
  have hf : Function.Bijective f := by
    rw [Fintype.bijective_iff_injective_and_card]
    refine ⟨fun x y hxy ↦ ?_, by simp [hij]⟩
    fin_cases x <;> fin_cases y <;> simp_all [f, Subtype.ext_iff, eq_comm]
  rw [← det_submatrix_equiv_self (Equiv.ofBijective f hf), det_fin_two]
  simp [f]

/-- The determinant of a `3 × 3` matrix indexed by any type with three elements. -/
theorem det_eq_of_card_eq_three [CommRing R] (A : Matrix n n R) (hn : Fintype.card n = 3)
    {a b c : n} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    A.det = A a a * A b b * A c c - A a a * A b c * A c b - A a b * A b a * A c c +
      A a b * A b c * A c a + A a c * A b a * A c b - A a c * A b b * A c a := by
  let f : Fin 3 → n := ![a, b, c]
  have hf : Function.Bijective f := by
    rw [Fintype.bijective_iff_injective_and_card]
    refine ⟨fun x y hxy ↦ ?_, by simp [hn]⟩
    fin_cases x <;> fin_cases y <;> simp_all [f, eq_comm]
  rw [← det_submatrix_equiv_self (Equiv.ofBijective f hf), det_fin_three]
  simp [f]

variable [Field 𝕂] {A B : Matrix n n 𝕂}

omit [Fintype n] [DecidableEq n] in
/-- On three indices, the two oriented 3-cycle products determine all oriented 3-cycle
products. -/
theorem cycle_three_of_cycles {a b c : n} (hx : ∀ x, x = a ∨ x = b ∨ x = c)
    (hc₁ : A a b * A b c * A c a = B a b * B b c * B c a)
    (hc₂ : A a c * A c b * A b a = B a c * B c b * B b a) :
    ∀ i j k, i ≠ j → i ≠ k → j ≠ k → A i j * A j k * A k i = B i j * B j k * B k i := by
  intro i j k hij hik hjk
  rcases hx i with rfl | rfl | rfl <;> rcases hx j with rfl | rfl | rfl <;>
    rcases hx k with rfl | rfl | rfl <;>
    first | contradiction | linear_combination hc₁ | linear_combination hc₂

section Core

variable (hn : Fintype.card n ≤ 3) (hA : A.IsIrred) (h1 : ∀ i, A i i = B i i)
  (h2 : ∀ i j, A i j * A j i = B i j * B j i)
  (h3 : ∀ i j k, i ≠ j → i ≠ k → j ≠ k → A i j * A j k * A k i = B i j * B j k * B k i)
include hn hA h1 h2 h3

/-- Diagonal similarity from cycle products, when some row `r` has no zero off the diagonal:
take `dᵣ = 1` and `dᵢ = Bᵣᵢ / Aᵣᵢ`. -/
private theorem diagSimilar_of_cycles_of_row {r : n} (hr : ∀ i, i ≠ r → A r i ≠ 0) :
    DiagSimilar A B := by
  have hreach {i j : n} (h : i ≠ j) := hA.ne_zero_or_of_card_le_three hn h
  have hB (i : n) (hi : i ≠ r) : B r i ≠ 0 := by
    intro h0
    rcases hreach hi with h | ⟨k, hki, hkr, hik, hkr'⟩
    · exact mul_ne_zero (hr i hi) h (by rw [h2, h0, zero_mul])
    · exact mul_ne_zero (mul_ne_zero (hr i hi) hik) hkr'
        (by rw [h3 r i k hi.symm hkr.symm hki.symm, h0, zero_mul, zero_mul])
  let d : n → 𝕂 := fun i ↦ if i = r then 1 else B r i / A r i
  have hd (i : n) : d i ≠ 0 := by
    by_cases hi : i = r
    · simp [d, hi]
    · simp only [d, hi, ↓reduceIte]
      exact div_ne_zero (hB i hi) (hr i hi)
  rw [diagSimilar_iff_forall_apply]
  refine ⟨fun i ↦ Units.mk0 (d i) (hd i), fun i j ↦ ?_⟩
  simp only [Units.val_inv_eq_inv_val, Units.val_mk0]
  rcases eq_or_ne i j with rfl | hij
  · rw [h1]
    field_simp [hd i]
  rcases eq_or_ne i r with rfl | hir
  · simp only [d, hij.symm, ↓reduceIte, one_mul, inv_div]
    field_simp [hB j hij.symm, hr j hij.symm]
  rcases eq_or_ne j r with rfl | hjr
  · simp only [d, hir, ↓reduceIte, inv_one, mul_one]
    rw [div_mul_eq_mul_div, eq_div_iff (hr i hir)]
    linear_combination h2 j i
  simp only [d, hir, hjr, ↓reduceIte, inv_div]
  field_simp [hr i hir, hB j hjr]
  -- `j` reaches `r` directly, or through `i`
  rcases hreach hjr with h | ⟨k, hkj, hkr, hjk, hkr'⟩
  · apply mul_left_cancel₀ h
    linear_combination B r j * h3 r i j hir.symm hjr.symm hij - B r i * B i j * h2 r j
  obtain rfl : i = k := by
    rcases eq_or_eq_or_eq_of_card_le_three hn hij hir hjr k with h | h | h
    exacts [h.symm, absurd h hkj, absurd h hkr]
  have h3' := h3 r j i hjr.symm hir.symm hij.symm
  have hB' : B j i * B i r ≠ 0 := by
    intro h0
    refine mul_ne_zero (mul_ne_zero (hr j hjr) hjk) hkr' ?_
    rw [h3', mul_assoc, h0, mul_zero]
  apply mul_left_cancel₀ hB'
  linear_combination -(A i j * A r i) * h3' + A r j * (B i j * B j i) * h2 r i +
    A r j * (A r i * A i r) * h2 i j

omit hA in
/-- Diagonal similarity from cycle products when `A` is the directed 3-cycle `r → s → t → r`:
scale along the cycle. -/
private theorem diagSimilar_of_cycles_of_cycle {r s t : n} (hrs : r ≠ s) (hrt : r ≠ t)
    (hst : s ≠ t) (hrs' : A r s ≠ 0) (hst' : A s t ≠ 0) (htr' : A t r ≠ 0) (hrt0 : A r t = 0)
    (hsr0 : A s r = 0) (hts0 : A t s = 0) : DiagSimilar A B := by
  have hcyc := h3 r s t hrs hrt hst
  have hB : B r s * B s t * B t r ≠ 0 := hcyc ▸ mul_ne_zero (mul_ne_zero hrs' hst') htr'
  have hBrs : B r s ≠ 0 := left_ne_zero_of_mul (left_ne_zero_of_mul hB)
  have hBst : B s t ≠ 0 := right_ne_zero_of_mul (left_ne_zero_of_mul hB)
  have hBtr : B t r ≠ 0 := right_ne_zero_of_mul hB
  -- the reverse edges vanish in `B` too
  have hBrt : B r t = 0 := by
    have := h2 r t
    rw [hrt0, zero_mul] at this
    exact (mul_eq_zero.1 this.symm).resolve_right hBtr
  have hBsr : B s r = 0 := by
    have := h2 r s
    rw [hsr0, mul_zero] at this
    exact (mul_eq_zero.1 this.symm).resolve_left hBrs
  have hBts : B t s = 0 := by
    have := h2 s t
    rw [hts0, mul_zero] at this
    exact (mul_eq_zero.1 this.symm).resolve_left hBst
  have hx := eq_or_eq_or_eq_of_card_le_three hn hrs hrt hst
  let d : n → 𝕂 := fun i ↦
    if i = r then 1 else if i = s then B r s / A r s else B r s * B s t / (A r s * A s t)
  have hd (i : n) : d i ≠ 0 := by
    rcases hx i with rfl | rfl | rfl
    · simp [d]
    · simp [d, hrs.symm, hBrs, hrs']
    · simp [d, hrt.symm, hst.symm, hBrs, hrs', hBst, hst']
  rw [diagSimilar_iff_forall_apply]
  refine ⟨fun i ↦ Units.mk0 (d i) (hd i), fun i j ↦ ?_⟩
  simp only [Units.val_inv_eq_inv_val, Units.val_mk0]
  rcases eq_or_ne i j with rfl | hij
  · rw [h1]
    field_simp [hd i]
  rcases hx i with rfl | rfl | rfl <;> rcases hx j with rfl | rfl | rfl <;>
    simp only [d, hrs.symm, hrt.symm, hst.symm, ↓reduceIte, hrt0, hsr0, hts0, hBrt, hBsr, hBts,
      mul_zero, zero_mul] <;> try contradiction
  · field_simp
  · field_simp
  · field_simp
    linear_combination hcyc

/-- **Hartfiel–Loewy, cycle form.** With at most three indices, an irreducible `A` is diagonally
similar to every `B` with the same diagonal, 2-cycle products and oriented 3-cycle products. -/
theorem diagSimilar_of_cycles : DiagSimilar A B := by
  have hreach {i j : n} (h : i ≠ j) := hA.ne_zero_or_of_card_le_three hn h
  by_cases hI : ∃ r, ∀ i, i ≠ r → A r i ≠ 0
  · obtain ⟨r, hr⟩ := hI
    exact diagSimilar_of_cycles_of_row hn hA h1 h2 h3 hr
  simp only [not_exists, not_forall, not_not] at hI
  rcases isEmpty_or_nonempty n with hE | ⟨⟨r⟩⟩
  · exact ⟨1, Subsingleton.elim _ _⟩
  -- otherwise every row has a zero off the diagonal, which forces a directed 3-cycle
  obtain ⟨t, htr, hrt0⟩ := hI r
  obtain ⟨s, hsr, hst, hrs', hst'⟩ := (hreach (Ne.symm htr)).resolve_left (not_not.2 hrt0)
  have hx := eq_or_eq_or_eq_of_card_le_three hn (Ne.symm hsr) (Ne.symm htr) hst
  have hsr0 : A s r = 0 := by
    obtain ⟨x, hxs, hsx⟩ := hI s
    rcases hx x with rfl | rfl | rfl
    exacts [hsx, absurd rfl hxs, absurd hsx hst']
  have htr' : A t r ≠ 0 := by
    rcases hreach htr with h | ⟨k, hkt, hkr, htk, hkr'⟩
    · exact h
    rcases hx k with rfl | rfl | rfl
    exacts [absurd rfl hkr, absurd hsr0 hkr', absurd rfl hkt]
  have hts0 : A t s = 0 := by
    obtain ⟨y, hyt, hty⟩ := hI t
    rcases hx y with rfl | rfl | rfl
    exacts [absurd hty htr', hty, absurd rfl hyt]
  exact diagSimilar_of_cycles_of_cycle hn h1 h2 h3 (Ne.symm hsr) (Ne.symm htr) hst hrs' hst'
    htr' hrt0 hsr0 hts0

end Core

end CardLeThree

section

variable {𝕂 n : Type*} [Fintype n] [DecidableEq n] [Field 𝕂] {A B : Matrix n n 𝕂}

/-- **CGGR Lemma 2.8(1)** (Hartfiel–Loewy 1984, Theorem 3): for `n ≤ 3`, principal minor
equivalence implies diagonal equivalence for irreducible matrices. -/
theorem diagEquivalent_of_card_le_three (hA : A.IsIrred) (hn : Fintype.card n ≤ 3)
    (h : A.PrincipalMinorEquivalent B) : DiagEquivalent A B := by
  have h1 (i : n) : A i i = B i i := by
    simpa only [det_principalSubmatrix_singleton] using h {i}
  have h2 (i j : n) : A i j * A j i = B i j * B j i := by
    rcases eq_or_ne i j with rfl | hij
    · rw [h1]
    have := h {i, j}
    rw [det_principalSubmatrix_pair _ hij, det_principalSubmatrix_pair _ hij, h1, h1] at this
    linear_combination -this
  have h2t (i j : n) : A i j * A j i = Bᵀ i j * Bᵀ j i := by
    rw [transpose_apply, transpose_apply, h2, mul_comm]
  rcases Nat.lt_or_ge (Fintype.card n) 3 with hn2 | hn3
  · -- there are no 3-cycles
    refine .inl (diagSimilar_of_cycles hn hA h1 h2 fun i j k hij hik hjk ↦ ?_)
    exact (not_distinct_three_of_card_le_two (by omega) hij hik hjk).elim
  obtain ⟨a, b, c, hab, hac, hbc, huniv⟩ :=
    Finset.card_eq_three.1 (show (Finset.univ : Finset n).card = 3 by rw [Finset.card_univ]; omega)
  have hx (x : n) : x = a ∨ x = b ∨ x = c := by simpa [huniv] using Finset.mem_univ x
  -- the two 3-cycle products of `B` are those of `A`, possibly swapped
  have hdet := h.det_eq
  rw [det_eq_of_card_eq_three _ (by omega) hab hac hbc,
    det_eq_of_card_eq_three _ (by omega) hab hac hbc, ← h1 a, ← h1 b, ← h1 c] at hdet
  have hsum : A a b * A b c * A c a + A a c * A c b * A b a =
      B a b * B b c * B c a + B a c * B c b * B b a := by
    linear_combination hdet + A a a * h2 b c + A c c * h2 a b + A b b * h2 a c
  have hprod : (A a b * A b c * A c a) * (A a c * A c b * A b a) =
      (B a b * B b c * B c a) * (B a c * B c b * B b a) := by
    linear_combination (A b c * A c b) * (A a c * A c a) * h2 a b +
      (B a b * B b a) * (A a c * A c a) * h2 b c + (B a b * B b a) * (B b c * B c b) * h2 a c
  have hroots : (A a b * A b c * A c a - B a b * B b c * B c a) *
      (A a b * A b c * A c a - B a c * B c b * B b a) = 0 := by
    linear_combination (A a b * A b c * A c a) * hsum - hprod
  rcases mul_eq_zero.1 hroots with hc | hc
  · refine .inl (diagSimilar_of_cycles hn hA h1 h2 (cycle_three_of_cycles hx ?_ ?_))
    · linear_combination hc
    · linear_combination hsum - hc
  · refine .inr (diagSimilar_of_cycles hn hA h1 h2t (cycle_three_of_cycles hx ?_ ?_))
    · simp only [transpose_apply]
      linear_combination hc
    · simp only [transpose_apply]
      linear_combination hsum - hc

end

/-- **CGGR Lemma 2.8**: an irreducible matrix without cuts is diagonally equivalent to every
matrix with the same principal minors. -/
theorem diagEquivalent_of_forall_not_hasCut.{u, v} (hL : LoewyNoCut.{u, v}) {𝕂 : Type v}
    [Field 𝕂] {n : Type u} [Fintype n] [DecidableEq n] {A B : Matrix n n 𝕂} (hA : A.IsIrred)
    (hX : ∀ X, ¬ A.HasCut X) (h : A.PrincipalMinorEquivalent B) : DiagEquivalent A B := by
  rcases le_or_gt (Fintype.card n) 3 with hn | hn
  · exact diagEquivalent_of_card_le_three hA hn h
  · exact hL 𝕂 n A B hn hA hX h

end Matrix
