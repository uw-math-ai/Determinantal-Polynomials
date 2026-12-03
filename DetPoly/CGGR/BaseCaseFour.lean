/-
Copyright (c) 2026 University of Washington Math AI Lab. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import DetPoly.CGGR.Induction

/-!
# CGGR Lemma 3.1: the base case `n = 4`

`Matrix.baseCaseFour_of_card_eq_four`: let `A` be a `4 × 4` matrix with nonzero off-diagonal
entries and `B` a matrix with the same principal minors. Then `A ~DE B`, or `A` and `B` have a
common cut, and `ct_X(A) ~DE B` for every common cut `X` and every factorization.
`Matrix.baseCaseFour_holds` restates it as the named hypothesis `BaseCaseFour`.

The full version of CGGR proves this in an appendix. The proof here is self-contained and uses
only Hartfiel–Loewy (`diagEquivalent_of_card_le_three`), not Loewy's theorem.

## Proof

*Every common cut.* For a common cut `X`, both `X + t` and `X̄ + s` have three elements, so
Hartfiel–Loewy applies to both sides, and `diagEquivalent_or_cutTranspose_of_diagEquivalent` (the
gluing step of CGGR Lemma 3.9) gives `A ~DE B` or `ct_X(A) ~DE B`
(`diagEquivalent_or_cutTranspose_of_card_eq_four`).

*Some common cut.* Fix a vertex `o` and call the others `x, y, z`. By Hartfiel–Loewy each
triangle `{o, i, j}` is *straight* (its two oriented 3-cycle products are those of `A`) or
*flipped* (they are swapped) (`triangle_cycles`). All straight gives `A ~DS B`, all flipped
gives `A ~DS Bᵀ` (`diagSimilar_of_triangles`). Up to replacing `B` by `Bᵀ` and renaming, the
remaining case is: `{o, x, y}` and `{o, x, z}` straight, `{o, y, z}` flipped. Rescale `B` so that
its row `o` is that of `A` (`exists_diagSimilar_row_eq`); then `B` agrees with `A` except on
`B y z` and `B z y`. In terms of `t i j = A i j / (A i o * A o j)`, the 3-cycle `x → y → z → x`
(Hartfiel–Loewy on `{x, y, z}`) and the sum of the six 4-cycles (from `det A = det B`,
`PrincipalMinorEquivalent.fourCycle_eq`) give

* `t y z = t z y`, so `{o, y, z}` is straight too and `A ~DS B`, or
* `t x y * t z x = t y x * t x z` and `t x y + t z x = t y x + t x z`.

In the second case `{t x y, t z x} = {t x z, t y x}`. If `t x y = t x z` and `t z x = t y x`, then
`{o, x} | {y, z}` is a cut of `A` and of `B`. If `t x y = t y x` and `t x z = t z x`, then
`A ~DS Bᵀ` (`core_flip_of_row_eq`).
-/

@[expose] public section

namespace Matrix

/-! ### Small determinants -/

section Determinants

variable {R n : Type*} [CommRing R] [Fintype n] [DecidableEq n]

omit [Fintype n] [DecidableEq n] in
/-- The determinant of a `4 × 4` matrix, grouped by cycle type. -/
theorem det_fin_four (A : Matrix (Fin 4) (Fin 4) R) :
    A.det = A 0 0 * A 1 1 * A 2 2 * A 3 3
      - A 0 1 * A 1 0 * A 2 2 * A 3 3 - A 0 2 * A 2 0 * A 1 1 * A 3 3
      - A 0 3 * A 3 0 * A 1 1 * A 2 2 - A 1 2 * A 2 1 * A 0 0 * A 3 3
      - A 1 3 * A 3 1 * A 0 0 * A 2 2 - A 2 3 * A 3 2 * A 0 0 * A 1 1
      + A 0 1 * A 1 0 * (A 2 3 * A 3 2) + A 0 2 * A 2 0 * (A 1 3 * A 3 1)
      + A 0 3 * A 3 0 * (A 1 2 * A 2 1)
      + (A 0 1 * A 1 2 * A 2 0 + A 0 2 * A 2 1 * A 1 0) * A 3 3
      + (A 0 1 * A 1 3 * A 3 0 + A 0 3 * A 3 1 * A 1 0) * A 2 2
      + (A 0 2 * A 2 3 * A 3 0 + A 0 3 * A 3 2 * A 2 0) * A 1 1
      + (A 1 2 * A 2 3 * A 3 1 + A 1 3 * A 3 2 * A 2 1) * A 0 0
      - (A 0 1 * A 1 2 * A 2 3 * A 3 0 + A 0 3 * A 3 2 * A 2 1 * A 1 0)
      - (A 0 1 * A 1 3 * A 3 2 * A 2 0 + A 0 2 * A 2 3 * A 3 1 * A 1 0)
      - (A 0 2 * A 2 1 * A 1 3 * A 3 0 + A 0 3 * A 3 1 * A 1 2 * A 2 0) := by
  rw [det_succ_row_zero]
  simp only [Fin.sum_univ_succ, det_fin_three, submatrix_apply, Fin.sum_univ_zero]
  simp +decide [Fin.succAbove]
  ring

/-- The determinant of a `4 × 4` matrix indexed by any type with four elements, grouped by cycle
type: the identity, six transpositions, three double transpositions, eight 3-cycles and six
4-cycles. -/
theorem det_eq_of_card_eq_four (A : Matrix n n R) (hn : Fintype.card n = 4) {a b c d : n}
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) :
    A.det = A a a * A b b * A c c * A d d
      - A a b * A b a * A c c * A d d - A a c * A c a * A b b * A d d
      - A a d * A d a * A b b * A c c - A b c * A c b * A a a * A d d
      - A b d * A d b * A a a * A c c - A c d * A d c * A a a * A b b
      + A a b * A b a * (A c d * A d c) + A a c * A c a * (A b d * A d b)
      + A a d * A d a * (A b c * A c b)
      + (A a b * A b c * A c a + A a c * A c b * A b a) * A d d
      + (A a b * A b d * A d a + A a d * A d b * A b a) * A c c
      + (A a c * A c d * A d a + A a d * A d c * A c a) * A b b
      + (A b c * A c d * A d b + A b d * A d c * A c b) * A a a
      - (A a b * A b c * A c d * A d a + A a d * A d c * A c b * A b a)
      - (A a b * A b d * A d c * A c a + A a c * A c d * A d b * A b a)
      - (A a c * A c b * A b d * A d a + A a d * A d b * A b c * A c a) := by
  let f : Fin 4 → n := ![a, b, c, d]
  have hf : Function.Bijective f := by
    rw [Fintype.bijective_iff_injective_and_card]
    refine ⟨fun x y hxy ↦ ?_, by simp [hn]⟩
    fin_cases x <;> fin_cases y <;> simp_all [f, eq_comm]
  rw [← det_submatrix_equiv_self (Equiv.ofBijective f hf), det_fin_four]
  simp [f]

omit [Fintype n] in
/-- A `3 × 3` principal minor. -/
theorem det_principalSubmatrix_triple (A : Matrix n n R) {a b c : n} (hab : a ≠ b) (hac : a ≠ c)
    (hbc : b ≠ c) :
    (A.principalSubmatrix {a, b, c}).det =
      A a a * A b b * A c c - A a a * A b c * A c b - A a b * A b a * A c c +
        A a b * A b c * A c a + A a c * A b a * A c b - A a c * A b b * A c a := by
  have hcard : Fintype.card ({a, b, c} : Finset n) = 3 := by
    rw [Fintype.card_coe, Finset.card_insert_of_notMem (by simp [hab, hac]),
      Finset.card_pair hbc]
  exact det_eq_of_card_eq_three (A.principalSubmatrix {a, b, c}) hcard
    (a := ⟨a, by simp⟩) (b := ⟨b, by simp⟩) (c := ⟨c, by simp⟩) (by simpa using hab)
    (by simpa using hac) (by simpa using hbc)

end Determinants

/-! ### Cycle sums fixed by principal minors -/

section Cycles

variable {𝕂 n : Type*} [Field 𝕂] [Fintype n] [DecidableEq n] {A B : Matrix n n 𝕂}

omit [Fintype n] in
/-- A `3 × 3` principal minor fixes the sum of the two oriented 3-cycle products. -/
theorem PrincipalMinorEquivalent.cycle_add_eq (h : A.PrincipalMinorEquivalent B) {a b c : n}
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    A a b * A b c * A c a + A a c * A c b * A b a =
      B a b * B b c * B c a + B a c * B c b * B b a := by
  have hdet := h {a, b, c}
  rw [det_principalSubmatrix_triple _ hab hac hbc, det_principalSubmatrix_triple _ hab hac hbc,
    ← h.diag_eq a, ← h.diag_eq b, ← h.diag_eq c] at hdet
  linear_combination hdet + A a a * h.mul_eq b c + A c c * h.mul_eq a b + A b b * h.mul_eq a c

/-- With four indices, principal minors fix the sum of the six oriented 4-cycle products. -/
theorem PrincipalMinorEquivalent.fourCycle_eq (hn : Fintype.card n = 4)
    (h : A.PrincipalMinorEquivalent B) {a b c d : n} (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d)
    (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) :
    A a b * A b c * A c d * A d a + A a d * A d c * A c b * A b a +
        (A a b * A b d * A d c * A c a + A a c * A c d * A d b * A b a) +
        (A a c * A c b * A b d * A d a + A a d * A d b * A b c * A c a) =
      B a b * B b c * B c d * B d a + B a d * B d c * B c b * B b a +
        (B a b * B b d * B d c * B c a + B a c * B c d * B d b * B b a) +
        (B a c * B c b * B b d * B d a + B a d * B d b * B b c * B c a) := by
  have hdet := h.det_eq
  rw [det_eq_of_card_eq_four _ hn hab hac had hbc hbd hcd,
    det_eq_of_card_eq_four _ hn hab hac had hbc hbd hcd,
    ← h.diag_eq a, ← h.diag_eq b, ← h.diag_eq c, ← h.diag_eq d] at hdet
  linear_combination -hdet - (A c c * A d d) * h.mul_eq a b - (A b b * A d d) * h.mul_eq a c -
    (A b b * A c c) * h.mul_eq a d - (A a a * A d d) * h.mul_eq b c -
    (A a a * A c c) * h.mul_eq b d - (A a a * A b b) * h.mul_eq c d +
    (A c d * A d c) * h.mul_eq a b + (B a b * B b a) * h.mul_eq c d +
    (A b d * A d b) * h.mul_eq a c + (B a c * B c a) * h.mul_eq b d +
    (A b c * A c b) * h.mul_eq a d + (B a d * B d a) * h.mul_eq b c +
    A d d * h.cycle_add_eq hab hac hbc + A c c * h.cycle_add_eq hab had hbd +
    A b b * h.cycle_add_eq hac had hcd + A a a * h.cycle_add_eq hbc hbd hcd

omit [Fintype n] in
/-- A 3-cycle product through `o` that repeats a vertex is fixed by principal minors. -/
theorem PrincipalMinorEquivalent.cycle_eq_of_degenerate (h : A.PrincipalMinorEquivalent B)
    {o i j : n} (hij : i = o ∨ j = o ∨ i = j) :
    A o i * A i j * A j o = B o i * B i j * B j o := by
  rcases hij with rfl | rfl | rfl
  · linear_combination (A i j * A j i) * h.diag_eq i + B i i * h.mul_eq i j
  · linear_combination (A j i * A i j) * h.diag_eq j + B j j * h.mul_eq j i
  · linear_combination (A o i * A i o) * h.diag_eq i + B i i * h.mul_eq o i

omit [Fintype n] in
/-- **Hartfiel–Loewy on a triangle `{o, i, j}`**, as cycle equations: the triangle is straight
(both oriented 3-cycle products agree) or flipped (they are swapped). -/
theorem triangle_cycles (hA : A.OffDiagNeZero) (h : A.PrincipalMinorEquivalent B) (o i j : n) :
    (A o i * A i j * A j o = B o i * B i j * B j o ∧
        A o j * A j i * A i o = B o j * B j i * B i o) ∨
      (A o i * A i j * A j o = B o j * B j i * B i o ∧
        A o j * A j i * A i o = B o i * B i j * B j o) := by
  set U : Finset n := {o, i, j}
  have hd : DiagEquivalent (A.principalSubmatrix U) (B.principalSubmatrix U) :=
    diagEquivalent_of_card_le_three (hA.principalSubmatrix U).isIrred
      (by rw [Fintype.card_coe]; exact Finset.card_le_three) (h.principalSubmatrix U)
  rcases hd.cycle_eq (r := o) (by simp [U]) with hc | hc
  · exact .inl ⟨hc i (by simp [U]) j (by simp [U]), hc j (by simp [U]) i (by simp [U])⟩
  · have h₁ := hc i (by simp [U]) j (by simp [U])
    have h₂ := hc j (by simp [U]) i (by simp [U])
    simp only [transpose_apply] at h₁ h₂
    exact .inr ⟨by linear_combination h₁, by linear_combination h₂⟩

/-- **Diagonal similarity from three triangles.** If every vertex is `o`, `x`, `y` or `z`, and
the oriented 3-cycle products of `A` and `B` agree on the triangles `{o, x, y}`, `{o, x, z}` and
`{o, y, z}`, then `A ~DS B`. -/
theorem diagSimilar_of_triangles (hA : A.OffDiagNeZero) (h : A.PrincipalMinorEquivalent B)
    {o x y z : n} (hw : ∀ w, w = o ∨ w = x ∨ w = y ∨ w = z)
    (hxy : A o x * A x y * A y o = B o x * B x y * B y o)
    (hyx : A o y * A y x * A x o = B o y * B y x * B x o)
    (hxz : A o x * A x z * A z o = B o x * B x z * B z o)
    (hzx : A o z * A z x * A x o = B o z * B z x * B x o)
    (hyz : A o y * A y z * A z o = B o y * B y z * B z o)
    (hzy : A o z * A z y * A y o = B o z * B z y * B y o) : DiagSimilar A B := by
  rw [hA.diagSimilar_iff o]
  refine ⟨h.diag_eq, h.mul_eq, fun i j ↦ ?_⟩
  rcases hw i with rfl | rfl | rfl | rfl <;> rcases hw j with rfl | rfl | rfl | rfl <;>
    first
    | assumption
    | exact h.cycle_eq_of_degenerate (by simp)

end Cycles

/-! ### One flipped triangle -/

section OneFlip

variable {𝕂 n : Type*} [Field 𝕂] [Fintype n] [DecidableEq n] {A B : Matrix n n 𝕂}

/-- Diagonal equivalence to `Bᵀ` is diagonal equivalence to `B`. -/
theorem DiagEquivalent.of_transpose_right (h : DiagEquivalent A Bᵀ) : DiagEquivalent A B := by
  rcases h with h | h
  · exact .inr h
  · rw [transpose_transpose] at h
    exact .inl h

/-- Rescale `B` by a diagonal similarity so that its row `o` is that of `A`. -/
theorem exists_diagSimilar_row_eq (hA : A.OffDiagNeZero) (hB : B.OffDiagNeZero) (o : n) :
    ∃ B' : Matrix n n 𝕂, DiagSimilar B' B ∧ ∀ j, j ≠ o → B' o j = A o j := by
  let e : n → 𝕂 := fun i ↦ if i = o then 1 else B o i / A o i
  have he (i : n) : e i ≠ 0 := by
    by_cases hi : i = o
    · simp [e, hi]
    · simp only [e, hi, ↓reduceIte]
      exact div_ne_zero (hB o i (Ne.symm hi)) (hA o i (Ne.symm hi))
  refine ⟨Matrix.of fun i j ↦ e i * B i j * (e j)⁻¹, ?_, fun j hj ↦ ?_⟩
  · rw [diagSimilar_iff_forall_apply]
    exact ⟨fun i ↦ Units.mk0 (e i) (he i), fun i j ↦ by simp⟩
  · have hBo := hB o j (Ne.symm hj)
    have hAo := hA o j (Ne.symm hj)
    simp only [of_apply, e, hj, ↓reduceIte, one_mul, inv_div]
    field_simp

/-- A cut `{o, x} | {y, z}` of a matrix indexed by `{o, x, y, z}`, from the two `2 × 2` cross
minors through the pivot `M o y`. -/
theorem hasCut_pair_of_mul_eq {M : Matrix n n 𝕂} {o x y z : n} (hox : o ≠ x) (hoy : o ≠ y)
    (hoz : o ≠ z) (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (hw : ∀ w, w = o ∨ w = x ∨ w = y ∨ w = z) (h₀ : M o y ≠ 0) (h₀' : M y o ≠ 0)
    (h₁ : M x z * M o y = M x y * M o z) (h₂ : M z x * M y o = M y x * M z o) :
    M.HasCut {o, x} := by
  have hc : Finset.univ \ {o, x} = {y, z} := by
    ext w
    simp only [Finset.mem_sdiff, Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton,
      true_and]
    rcases hw w with rfl | rfl | rfl | rfl <;>
      simp [hox, hoy, hoz, hxy, hxz, hyz, hox.symm, hoy.symm, hoz.symm, hxy.symm, hxz.symm,
        hyz.symm]
  rw [hasCut_iff_hasCutIn]
  refine hasCutIn_of_pivot (Finset.subset_univ _) (by rw [Finset.card_pair hox])
    (by rw [hc, Finset.card_pair hyz]) h₀ h₀' ?_ ?_ <;>
  · intro i hi j hj
    rw [hc] at hj
    simp only [Finset.mem_insert, Finset.mem_singleton] at hi hj
    rcases hi with rfl | rfl <;> rcases hj with rfl | rfl <;>
      first
      | ring
      | linear_combination h₁
      | linear_combination h₂

/-- **One flipped triangle**, with `B` rescaled so that its row `o` is that of `A`. The triangles
`{o, x, y}` and `{o, x, z}` are straight, so `B` agrees with `A` off `B y z` and `B z y`, and
`{o, y, z}` is flipped. Then `A ~DE B`, or `{o, x}` is a common cut. -/
theorem core_flip_of_row_eq (hn : Fintype.card n = 4) (hA : A.OffDiagNeZero)
    (h : A.PrincipalMinorEquivalent B) {o x y z : n} (hox : o ≠ x) (hoy : o ≠ y) (hoz : o ≠ z)
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) (hw : ∀ w, w = o ∨ w = x ∨ w = y ∨ w = z)
    (hrow : ∀ j, j ≠ o → B o j = A o j)
    (bxy : B x y = A x y) (byx : B y x = A y x) (bxz : B x z = A x z) (bzx : B z x = A z x)
    (fyz : A o y * A y z * A z o = A o z * B z y * A y o)
    (fzy : A o z * A z y * A y o = A o y * B y z * A z o) :
    DiagEquivalent A B ∨ (A.HasCut {o, x} ∧ B.HasCut {o, x}) := by
  have hcol (j : n) (hj : j ≠ o) : B j o = A j o := by
    have := h.mul_eq o j
    rw [hrow j hj] at this
    exact (mul_left_cancel₀ (hA o j (Ne.symm hj)) this).symm
  have box := hrow x hox.symm
  have boy := hrow y hoy.symm
  have boz := hrow z hoz.symm
  have bxo := hcol x hox.symm
  have byo := hcol y hoy.symm
  have bzo := hcol z hoz.symm
  -- once the two remaining entries agree, `B = A`
  have hBA (hβ : B y z = A y z) (hγ : B z y = A z y) : DiagEquivalent A B := by
    have : B = A := by
      ext i j
      rcases hw i with rfl | rfl | rfl | rfl <;> rcases hw j with rfl | rfl | rfl | rfl <;>
        first
        | exact (h.diag_eq _).symm
        | assumption
    exact this ▸ DiagEquivalent.refl A
  -- the sum of the 4-cycles: only the four through the edge `{y, z}` can differ
  have h4 := h.fourCycle_eq hn hox hoy hoz hxy hxz hyz
  simp only [box, boy, boz, bxo, byo, bzo, bxy, byx, bxz, bzx] at h4
  -- the triangle `{x, y, z}`
  rcases triangle_cycles hA h x y z with ⟨t₁, -⟩ | ⟨t₁, -⟩
  · -- straight: `B y z = A y z`, and then `B z y = A z y`
    rw [bxy, bzx] at t₁
    have hβ : B y z = A y z := by
      apply mul_left_cancel₀ (mul_ne_zero (hA x y hxy) (hA z x hxz.symm))
      linear_combination -t₁
    refine .inl (hBA hβ ?_)
    rw [hβ] at fzy
    apply mul_left_cancel₀ (mul_ne_zero (hA o z hoz) (hA y o hoy.symm))
    linear_combination -fyz - fzy
  -- flipped
  rw [bxz, byx] at t₁
  by_cases hτ : A o y * A y z * A z o = A o z * A z y * A y o
  · refine .inl (hBA ?_ ?_)
    · apply mul_left_cancel₀ (mul_ne_zero (hA o y hoy) (hA z o hoz.symm))
      linear_combination -fzy - hτ
    · apply mul_left_cancel₀ (mul_ne_zero (hA o z hoz) (hA y o hoy.symm))
      linear_combination -fyz + hτ
  -- `t x y * t z x = t y x * t x z`, from the triangle `{x, y, z}`
  have hH : A x y * A z x * (A o z * A y o) = A y x * A x z * (A o y * A z o) := by
    apply mul_left_cancel₀ (hA y z hyz)
    linear_combination (A o z * A y o) * t₁ - (A x z * A y x) * fyz
  -- `t x y + t z x = t y x + t x z`, from the 4-cycles
  have hG : (A o x * A x y * A z o + A o y * A z x * A x o) * (A o z * A y o) =
      (A o z * A y x * A x o + A o x * A x z * A y o) * (A o y * A z o) := by
    apply mul_left_cancel₀ (sub_ne_zero.2 hτ)
    linear_combination (A o y * A z o * A o z * A y o) * h4 -
      ((A o x * A x y * A z o + A o y * A z x * A x o) * A o z * A y o) * fzy -
      ((A o z * A y x * A x o + A o x * A x z * A y o) * A o y * A z o) * fyz
  -- hence `(t x y - t x z) (t x y - t y x) = 0`
  have hfac : A z o * ((A x y * A o z - A x z * A o y) *
      (A x y * A y o * A o x - A y x * A x o * A o y)) = 0 := by
    linear_combination A x y * hG - A x o * A o y * hH
  rcases mul_eq_zero.1 hfac with h0 | h0
  · exact absurd h0 (hA z o hoz.symm)
  rcases mul_eq_zero.1 h0 with hc₁ | hc₂
  · -- `t x y = t x z` and `t z x = t y x`: the common cut `{o, x}`
    have c₁ : A x z * A o y = A x y * A o z := by linear_combination -hc₁
    have c₂ : A z x * A y o = A y x * A z o := by
      apply mul_left_cancel₀
        (mul_ne_zero (mul_ne_zero (hA x o hox.symm) (hA o y hoy)) (hA o z hoz))
      linear_combination hG - (A o x * A y o * A z o) * hc₁
    refine .inr ⟨hasCut_pair_of_mul_eq hox hoy hoz hxy hxz hyz hw (hA o y hoy)
      (hA y o hoy.symm) c₁ c₂, hasCut_pair_of_mul_eq hox hoy hoz hxy hxz hyz hw
      (by rw [boy]; exact hA o y hoy) (by rw [byo]; exact hA y o hoy.symm)
      (by rw [bxz, boy, bxy, boz]; exact c₁) (by rw [bzx, byo, byx, bzo]; exact c₂)⟩
  · -- `t x y = t y x` and `t x z = t z x`: the two straight triangles are symmetric, `A ~DS Bᵀ`
    have e₁ : A o x * A x y * A y o = A o y * A y x * A x o := by linear_combination hc₂
    have e₂ : A o x * A x z * A z o = A o z * A z x * A x o := by
      apply mul_left_cancel₀ (mul_ne_zero (hA o y hoy) (hA y o hoy.symm))
      linear_combination -hG + (A o z * A z o) * e₁
    refine .inl (.inr (diagSimilar_of_triangles hA h.transpose_right hw ?_ ?_ ?_ ?_ ?_ ?_)) <;>
      simp only [transpose_apply, box, boy, boz, bxo, byo, bzo, bxy, byx, bxz, bzx]
    · linear_combination e₁
    · linear_combination -e₁
    · linear_combination e₂
    · linear_combination -e₂
    · linear_combination fyz
    · linear_combination fzy

/-- **One flipped triangle.** If `{o, x, y}` and `{o, x, z}` are straight and `{o, y, z}` is
flipped, then `A ~DE B`, or `{o, x}` is a common cut of `A` and `B`. -/
theorem core_flip (hn : Fintype.card n = 4) (hA : A.OffDiagNeZero)
    (h : A.PrincipalMinorEquivalent B) {o x y z : n} (hox : o ≠ x) (hoy : o ≠ y) (hoz : o ≠ z)
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) (hw : ∀ w, w = o ∨ w = x ∨ w = y ∨ w = z)
    (sxy : A o x * A x y * A y o = B o x * B x y * B y o)
    (syx : A o y * A y x * A x o = B o y * B y x * B x o)
    (sxz : A o x * A x z * A z o = B o x * B x z * B z o)
    (szx : A o z * A z x * A x o = B o z * B z x * B x o)
    (fyz : A o y * A y z * A z o = B o z * B z y * B y o)
    (fzy : A o z * A z y * A y o = B o y * B y z * B z o) :
    DiagEquivalent A B ∨ (A.HasCut {o, x} ∧ B.HasCut {o, x}) := by
  obtain ⟨B', hB'B, hrow⟩ := exists_diagSimilar_row_eq hA (hA.of_principalMinorEquivalent h) o
  have h' : A.PrincipalMinorEquivalent B' := h.trans hB'B.symm.principalMinorEquivalent
  have hc := (((hA.of_principalMinorEquivalent h').diagSimilar_iff o).1 hB'B).2.2
  have hcol (j : n) (hj : j ≠ o) : B' j o = A j o := by
    have := h'.mul_eq o j
    rw [hrow j hj] at this
    exact (mul_left_cancel₀ (hA o j (Ne.symm hj)) this).symm
  have norm (i j : n) (hi : i ≠ o) (hj : j ≠ o)
      (hij : A o i * A i j * A j o = B o i * B i j * B j o) : B' i j = A i j := by
    rw [← hc i j, hrow i hi, hcol j hj] at hij
    apply mul_left_cancel₀ (mul_ne_zero (hA o i (Ne.symm hi)) (hA j o hj))
    linear_combination -hij
  rw [← hc z y, hrow z hoz.symm, hcol y hoy.symm] at fyz
  rw [← hc y z, hrow y hoy.symm, hcol z hoz.symm] at fzy
  rcases core_flip_of_row_eq hn hA h' hox hoy hoz hxy hxz hyz hw hrow
    (norm x y hox.symm hoy.symm sxy) (norm y x hoy.symm hox.symm syx)
    (norm x z hox.symm hoz.symm sxz) (norm z x hoz.symm hox.symm szx) fyz fzy with hd | ⟨hcA, hcB⟩
  · exact .inl (hd.trans hB'B.diagEquivalent)
  · exact .inr ⟨hcA, hB'B.hasCut_iff.1 hcB⟩

end OneFlip

/-! ### CGGR Lemma 3.1 -/

section Lemma31

variable {𝕂 n : Type*} [Field 𝕂] [Fintype n] [DecidableEq n] {A B : Matrix n n 𝕂}

/-- **A common cut exists.** If `A` (`4 × 4`, nonzero off-diagonal entries) and `B` have the same
principal minors and are not diagonally equivalent, they have a common cut. Fix `o`: each of the
triangles `{o, x, y}`, `{o, x, z}`, `{o, y, z}` is straight or flipped. All straight or all flipped
gives `A ~DE B`. Otherwise exactly one triangle is flipped for `B` or for `Bᵀ`, and `core_flip`
applies after renaming. -/
theorem exists_hasCut_of_not_diagEquivalent (hn : Fintype.card n = 4) (hA : A.OffDiagNeZero)
    (h : A.PrincipalMinorEquivalent B) (hne : ¬ DiagEquivalent A B) :
    ∃ X : Finset n, A.HasCut X ∧ B.HasCut X := by
  obtain ⟨o, s, hos, hins, hs⟩ := Finset.card_eq_succ.1
    (show (Finset.univ : Finset n).card = 3 + 1 by rw [Finset.card_univ, hn])
  obtain ⟨x, y, z, hxy, hxz, hyz, rfl⟩ := Finset.card_eq_three.1 hs
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hos
  obtain ⟨hox, hoy, hoz⟩ := hos
  have hw (w : n) : w = o ∨ w = x ∨ w = y ∨ w = z := by
    have := Finset.mem_univ w
    rw [← hins] at this
    simpa using this
  have hw₁ (w : n) : w = o ∨ w = y ∨ w = x ∨ w = z := by rcases hw w with h | h | h | h <;> simp [h]
  have hw₂ (w : n) : w = o ∨ w = z ∨ w = x ∨ w = y := by rcases hw w with h | h | h | h <;> simp [h]
  have hT := h.transpose_right
  -- conclusions for `B` and for `Bᵀ`
  have hB {X : Finset n} (hX : DiagEquivalent A B ∨ (A.HasCut X ∧ B.HasCut X)) :
      ∃ X : Finset n, A.HasCut X ∧ B.HasCut X := hX.elim (absurd · hne) (⟨X, ·⟩)
  have hBT {X : Finset n} (hX : DiagEquivalent A Bᵀ ∨ (A.HasCut X ∧ Bᵀ.HasCut X)) :
      ∃ X : Finset n, A.HasCut X ∧ B.HasCut X :=
    hX.elim (fun hd ↦ absurd hd.of_transpose_right hne)
      fun hX ↦ ⟨X, hX.1, hasCut_transpose_iff.1 hX.2⟩
  rcases triangle_cycles hA h o x y with ⟨sxy, syx⟩ | ⟨fxy, fyx⟩ <;>
  rcases triangle_cycles hA h o x z with ⟨sxz, szx⟩ | ⟨fxz, fzx⟩ <;>
  rcases triangle_cycles hA h o y z with ⟨syz, szy⟩ | ⟨fyz, fzy⟩
  · exact absurd (.inl (diagSimilar_of_triangles hA h hw sxy syx sxz szx syz szy)) hne
  · exact hB (core_flip hn hA h hox hoy hoz hxy hxz hyz hw sxy syx sxz szx fyz fzy)
  · exact hB (core_flip hn hA h hoy hox hoz hxy.symm hyz hxz hw₁ syx sxy syz szy fxz fzx)
  · -- for `Bᵀ`, only `{o, x, y}` is flipped
    refine hBT (core_flip hn hA hT hoz hox hoy hxz.symm hyz.symm hxy hw₂ ?_ ?_ ?_ ?_ ?_ ?_) <;>
      simp only [transpose_apply]
    · linear_combination fzx
    · linear_combination fxz
    · linear_combination fzy
    · linear_combination fyz
    · linear_combination sxy
    · linear_combination syx
  · exact hB (core_flip hn hA h hoz hox hoy hxz.symm hyz.symm hxy hw₂ szx sxz szy syz fxy fyx)
  · -- for `Bᵀ`, only `{o, x, z}` is flipped
    refine hBT (core_flip hn hA hT hoy hox hoz hxy.symm hyz hxz hw₁ ?_ ?_ ?_ ?_ ?_ ?_) <;>
      simp only [transpose_apply]
    · linear_combination fyx
    · linear_combination fxy
    · linear_combination fyz
    · linear_combination fzy
    · linear_combination sxz
    · linear_combination szx
  · -- for `Bᵀ`, only `{o, y, z}` is flipped
    refine hBT (core_flip hn hA hT hox hoy hoz hxy hxz hyz hw ?_ ?_ ?_ ?_ ?_ ?_) <;>
      simp only [transpose_apply]
    · linear_combination fxy
    · linear_combination fyx
    · linear_combination fxz
    · linear_combination fzx
    · linear_combination syz
    · linear_combination szy
  · refine absurd (.inr (diagSimilar_of_triangles hA hT hw ?_ ?_ ?_ ?_ ?_ ?_)) hne <;>
      simp only [transpose_apply]
    · linear_combination fxy
    · linear_combination fyx
    · linear_combination fxz
    · linear_combination fzx
    · linear_combination fyz
    · linear_combination fzy

/-- **Every common cut works.** For a common cut `X` of `4 × 4` matrices, both sides `X + t` and
`X̄ + s` have three elements, so Hartfiel–Loewy and the gluing step of CGGR Lemma 3.9 give
`A ~DE B` or `ct_X(A) ~DE B`. -/
theorem diagEquivalent_or_cutTranspose_of_card_eq_four (hn : Fintype.card n = 4)
    (hA : A.OffDiagNeZero) (h : A.PrincipalMinorEquivalent B) {X : Finset n} (hXA : A.HasCut X)
    (hXB : B.HasCut X) {p q u v : n → 𝕂} (hf : A.IsCutFactorization X p q u v) :
    DiagEquivalent A B ∨ DiagEquivalent (A.cutTranspose X p q u v) B := by
  obtain ⟨s, hs⟩ := hXA.nonempty
  obtain ⟨t, ht⟩ := hXA.compl_nonempty
  rw [Finset.mem_compl] at ht
  have hc := Finset.card_compl X
  have h₁ := hXA.1
  have h₂ := hXA.2.1
  rw [hn] at hc
  have h3 (U : Finset n) (hU : U.card ≤ 3) :
      DiagEquivalent (A.principalSubmatrix U) (B.principalSubmatrix U) :=
    diagEquivalent_of_card_le_three (hA.principalSubmatrix U).isIrred
      (by rwa [Fintype.card_coe]) (h.principalSubmatrix U)
  exact diagEquivalent_or_cutTranspose_of_diagEquivalent hA h hXA hXB hs ht
    (h3 _ ((Finset.card_insert_le _ _).trans (by omega)))
    (h3 _ ((Finset.card_insert_le _ _).trans (by omega))) hf

/-- **CGGR Lemma 3.1** (the base case `n = 4`). Let `A` be `4 × 4` with nonzero off-diagonal
entries, and let `B` have the same principal minors. Then `A ~DE B`, or `A` and `B` have a common
cut and `ct_X(A) ~DE B` for every common cut `X` and every factorization of its cross blocks. -/
theorem baseCaseFour_of_card_eq_four (hn : Fintype.card n = 4) (hA : A.OffDiagNeZero)
    (h : A.PrincipalMinorEquivalent B) :
    DiagEquivalent A B ∨
      ((∃ X : Finset n, A.HasCut X ∧ B.HasCut X) ∧
        ∀ (X : Finset n) (p q r s : n → 𝕂), A.HasCut X → B.HasCut X →
          A.IsCutFactorization X p q r s → DiagEquivalent (A.cutTranspose X p q r s) B) := by
  by_cases hd : DiagEquivalent A B
  · exact .inl hd
  refine .inr ⟨exists_hasCut_of_not_diagEquivalent hn hA h hd, fun X p q r s hXA hXB hf ↦ ?_⟩
  exact (diagEquivalent_or_cutTranspose_of_card_eq_four hn hA h hXA hXB hf).resolve_left hd

end Lemma31

/-- **CGGR Lemma 3.1**, as the named hypothesis `BaseCaseFour`. -/
theorem baseCaseFour_holds.{u, v} : BaseCaseFour.{u, v} :=
  fun _ _ _ _ _ _ _ hn hA h ↦ baseCaseFour_of_card_eq_four hn hA h

end Matrix
