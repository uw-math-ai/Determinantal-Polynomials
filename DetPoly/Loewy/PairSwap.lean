/-
Copyright (c) 2026 University of Washington Math AI Lab. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import DetPoly.CGGR.BaseCaseFour

/-!
# The pair-swap theorem

This file replaces Theorems 2, 3, 4 and Lemmas 2, 3, 4 of Loewy, *Principal minors and diagonal
similarity of matrices* (LAA 78, 1986). Those results treat the case where the sets `S₁`, `S₂`
of the main proof are small, by long explicit determinant computations. After a normalization
(`DetPoly/Loewy/SForm.lean`) all those cases reduce to the following statement about a single
matrix.

Let `S` be a matrix, symmetric except in row and column `c` and in the pair `S a b`, `S b a`,
and suppose `S a b ≠ S b a`. Let `swap S` exchange `S a b` and `S b a`. If `S` and `swap S` have
the same principal minors, then (`pairSwap`) there is `φ ⊆ R` (with `R` the indices other than
`a, b, c` under consideration) such that the rows `{a, b} ∪ φ` of the columns
`[S[·, c] | S[c, ·]ᵀ | S[·, R \ φ]]` span a space of dimension at most one.

The proof is an induction on `|R|`. For `r ∈ R`, adjoin a transcendental `t` to the entry
`S r r` and take the Schur complement at `r` (`pivotAt`). This keeps all the hypotheses (with
`R` replaced by `R \ {r}`, over `RatFunc F`). The `2 × 2` minors of the Schur complement are
affine in `1 / (S r r + t)` (`minor_split`); both coefficients vanish, and `rankOne_extend` puts
`r` on one of the two sides. The base case `R = ∅` is the `3 × 3` determinant.

Equivalently (checked symbolically for `|T| ≤ 3`, not used here): for `α = {a, b, c} ∪ T`,
`det S[α] - det (swap S)[α] = -(S a b - S b a) · det [S[·, c] | S[c, ·]ᵀ | S[{a, b} ∪ T, T]]`,
so the hypothesis is a determinantal Frobenius–König condition, in the spirit of
Hartfiel–Loewy's Theorem 2.
-/

@[expose] public section

namespace Matrix

namespace Loewy

open Finset

/-! ### Elementary lemmas -/

section Elementary

/-- Vanishing `2 × 2` minors of the block of `M : ι → κ → F` on rows `I` and columns `J`. -/
def Rank1On {ι κ F : Type*} [Mul F] (M : ι → κ → F) (I : Set ι) (J : Set κ) : Prop :=
  ∀ i ∈ I, ∀ k ∈ I, ∀ o ∈ J, ∀ o' ∈ J, M i o * M k o' = M i o' * M k o

variable {ι κ F : Type*} [Field F] {M : ι → κ → F} {I I' : Set ι} {J J' : Set κ}

theorem Rank1On.mono (h : Rank1On M I J) (hI : I' ⊆ I) (hJ : J' ⊆ J) : Rank1On M I' J' :=
  fun i hi k hk o ho o' ho' ↦ h i (hI hi) k (hI hk) o (hJ ho) o' (hJ ho')

/-- Adding a column compatible with a rank-one block. -/
theorem Rank1On.insert_col (h : Rank1On M I J) {o₀ : κ}
    (h₀ : ∀ i ∈ I, ∀ k ∈ I, ∀ o ∈ J, M i o * M k o₀ = M i o₀ * M k o) :
    Rank1On M I (insert o₀ J) := by
  intro i hi k hk o ho o' ho'
  rcases ho with rfl | ho <;> rcases ho' with rfl | ho'
  · ring
  · linear_combination h₀ k hk i hi o' ho'
  · exact h₀ i hi k hk o ho
  · exact h i hi k hk o ho o' ho'

/-- Adding a row compatible with a rank-one block. -/
theorem Rank1On.insert_row (h : Rank1On M I J) {i₀ : ι}
    (h₀ : ∀ i ∈ I, ∀ o ∈ J, ∀ o' ∈ J, M i o * M i₀ o' = M i o' * M i₀ o) :
    Rank1On M (insert i₀ I) J := by
  intro i hi k hk o ho o' ho'
  rcases hi with rfl | hi <;> rcases hk with rfl | hk
  · ring
  · linear_combination h₀ k hk o' ho' o ho
  · exact h₀ i hi o ho o' ho'
  · exact h i hi k hk o ho o' ho'

/-- **Extending a rank-one block.** Let the block `M[I, J]` have rank at most one, and let `u`
(a new column) and `w` (a new row) satisfy the mixed `3 × 3` minor conditions `h1`. Then `u` is
compatible with the block, or `w` is. -/
theorem rankOne_extend {u : ι → F} {w : κ → F}
    (h0 : Rank1On M I J)
    (h1 : ∀ i ∈ I, ∀ k ∈ I, ∀ o ∈ J, ∀ o' ∈ J,
      M i o * u k * w o' + u i * w o * M k o' = M i o' * u k * w o + u i * w o' * M k o) :
    (∀ i ∈ I, ∀ k ∈ I, ∀ o ∈ J, M i o * u k = u i * M k o) ∨
      (∀ i ∈ I, ∀ o ∈ J, ∀ o' ∈ J, M i o * w o' = M i o' * w o) := by
  by_cases hz : ∃ i ∈ I, ∃ o ∈ J, M i o ≠ 0
  swap
  · push Not at hz
    left
    intro i hi k hk o ho
    rw [hz i hi o ho, hz k hk o ho]
    ring
  obtain ⟨i₀, hi₀, o₀, ho₀, hM⟩ := hz
  have hf : ∀ i ∈ I, ∀ o ∈ J, M i o = M i o₀ * (M i₀ o / M i₀ o₀) := by
    intro i hi o ho
    rw [mul_div_assoc', eq_div_iff hM]
    linear_combination h0 i hi i₀ hi₀ o ho o₀ ho₀
  by_cases hx : ∃ i ∈ I, ∃ k ∈ I, M i o₀ * u k ≠ u i * M k o₀
  · right
    obtain ⟨i₁, hi₁, k₁, hk₁, hne⟩ := hx
    intro i hi o ho o' ho'
    have key := h1 i₁ hi₁ k₁ hk₁ o ho o' ho'
    rw [hf i₁ hi₁ o ho, hf k₁ hk₁ o' ho', hf i₁ hi₁ o' ho', hf k₁ hk₁ o ho] at key
    have hprod : (M i₁ o₀ * u k₁ - u i₁ * M k₁ o₀) *
        (M i₀ o / M i₀ o₀ * w o' - M i₀ o' / M i₀ o₀ * w o) = 0 := by
      linear_combination key
    have hY := (mul_eq_zero.1 hprod).resolve_left (sub_ne_zero.2 hne)
    rw [hf i hi o ho, hf i hi o' ho']
    linear_combination M i o₀ * hY
  · left
    push Not at hx
    intro i hi k hk o ho
    rw [hf i hi o ho, hf k hk o ho]
    linear_combination (M i₀ o / M i₀ o₀) * hx i hi k hk

/-- If `ι m₀ * (ι a + t) = ι m₁` for an element `t` outside the image of `ι`, then
`m₀ = m₁ = 0`. -/
theorem eq_zero_of_mul_add_eq {K : Type*} [Field K] (ι : F →+* K) {t : K}
    (ht : ∀ c, ι c ≠ t) {a m₀ m₁ : F} (h : ι m₀ * (ι a + t) = ι m₁) : m₀ = 0 ∧ m₁ = 0 := by
  have h0 : m₀ = 0 := by
    by_contra hm
    apply ht (m₁ / m₀ - a)
    have hm' : ι m₀ ≠ 0 := (map_ne_zero ι).2 hm
    rw [map_sub, map_div₀, ← h]
    field_simp
    ring
  refine ⟨h0, ?_⟩
  rw [h0, map_zero, zero_mul, eq_comm, map_eq_zero] at h
  exact h

/-- **A `2 × 2` minor of a generic rank-one perturbation.** If `ι a + t` is a transcendental
pivot, a `2 × 2` minor of `M - u wᵀ / (a + t)` vanishes iff the minor of `M` and the mixed
`3 × 3` term both vanish. -/
theorem minor_split {K : Type*} [Field K] (ι : F →+* K) {t : K}
    (ht : ∀ c, ι c ≠ t) (a M₁ M₂ M₃ M₄ ui uk wo wo' : F)
    (h : (ι M₁ - ι ui * ι wo / (ι a + t)) * (ι M₂ - ι uk * ι wo' / (ι a + t)) =
      (ι M₃ - ι ui * ι wo' / (ι a + t)) * (ι M₄ - ι uk * ι wo / (ι a + t))) :
    M₁ * M₂ = M₃ * M₄ ∧ M₁ * uk * wo' + ui * wo * M₂ = M₃ * uk * wo + ui * wo' * M₄ := by
  have hd : ι a + t ≠ 0 := fun h0 ↦ ht (-a) (by rw [map_neg]; linear_combination -h0)
  have key : ι (M₁ * M₂ - M₃ * M₄) * (ι a + t) =
      ι (M₁ * uk * wo' + ui * wo * M₂ - (M₃ * uk * wo + ui * wo' * M₄)) := by
    simp only [map_sub, map_mul, map_add]
    field_simp at h
    apply mul_left_cancel₀ hd
    linear_combination h
  obtain ⟨h₀, h₁⟩ := eq_zero_of_mul_add_eq ι ht key
  exact ⟨sub_eq_zero.1 h₀, sub_eq_zero.1 h₁⟩

/-- In `RatFunc F`, the variable `X` is not a constant. -/
theorem RatFunc.C_ne_X (c : F) : RatFunc.C c ≠ (RatFunc.X : RatFunc F) := by
  rw [← RatFunc.algebraMap_C, ← RatFunc.algebraMap_X]
  exact fun h ↦ Polynomial.X_ne_C c ((RatFunc.algebraMap_injective F) h).symm

end Elementary

/-! ### Schur complement at one index -/

section Pivot

variable {K n : Type*} [Field K] [DecidableEq n]

/-- The Schur complement of the entry `M r r`, kept as an `n × n` matrix: row and column `r`
become zero. -/
def pivotAt (M : Matrix n n K) (r : n) : Matrix n n K :=
  of fun i j ↦ M i j - M i r * M r j / M r r

/-- `insert r α ≃ Unit ⊕ α` for `r ∉ α`. -/
def insertEquiv (r : n) (α : Finset n) (hr : r ∉ α) : Unit ⊕ α ≃ ↥(insert r α) where
  toFun x := Sum.elim (fun _ ↦ ⟨r, mem_insert_self r α⟩)
    (fun i : α ↦ ⟨i, mem_insert_of_mem i.2⟩) x
  invFun j := if h : (j : n) = r then Sum.inl () else
    Sum.inr ⟨j, (mem_insert.1 j.2).resolve_left h⟩
  left_inv x := by
    rcases x with ⟨⟩ | ⟨i, hi⟩
    · simp
    · have : i ≠ r := fun h ↦ hr (h ▸ hi)
      simp [this]
  right_inv j := by
    obtain ⟨j, hj⟩ := j
    by_cases h : j = r
    · subst h; simp
    · simp [h]

/-- **Schur complement formula** for one pivot: `det (M / M r r)[α] · M r r = det M[α ∪ {r}]`. -/
theorem det_pivotAt (M : Matrix n n K) (r : n) (hd : M r r ≠ 0) (α : Finset n) (hr : r ∉ α) :
    ((pivotAt M r).submatrix ((↑) : α → n) ((↑) : α → n)).det * M r r =
      (M.submatrix ((↑) : ↥(insert r α) → n) (↑)).det := by
  rw [← det_submatrix_equiv_self (insertEquiv r α hr)]
  have hblk : (M.submatrix ((↑) : ↥(insert r α) → n) (↑)).submatrix
      (insertEquiv r α hr) (insertEquiv r α hr) =
      fromBlocks (of fun _ _ : Unit ↦ M r r) (of fun _ (j : α) ↦ M r j)
        (of fun (i : α) _ ↦ M i r) (M.submatrix ((↑) : α → n) (↑)) := by
    ext (x | x) (y | y) <;> rfl
  let inst : Invertible (of fun _ _ : Unit ↦ M r r) :=
    ⟨of fun _ _ ↦ (M r r)⁻¹, by ext; simp [Matrix.mul_apply, hd],
      by ext; simp [Matrix.mul_apply, hd]⟩
  rw [hblk, det_fromBlocks₁₁, Matrix.det_unique (of fun _ _ : Unit ↦ M r r), of_apply, mul_comm]
  congr 2
  ext i j
  simp [pivotAt, inst, Matrix.mul_apply, div_eq_mul_inv]
  ring

omit [DecidableEq n] in
theorem pivotAt_row (M : Matrix n n K) {r : n} (hd : M r r ≠ 0) (j : n) : pivotAt M r r j = 0 := by
  simp [pivotAt, hd]

omit [DecidableEq n] in
theorem pivotAt_col (M : Matrix n n K) {r : n} (hd : M r r ≠ 0) (i : n) : pivotAt M r i r = 0 := by
  simp only [pivotAt, of_apply]
  field_simp
  ring

end Pivot

/-! ### The pair-swap theorem -/

section PairSwap

variable {n : Type*} [DecidableEq n]

/-- Exchange the entries `S a b` and `S b a`. -/
def swapPair {F : Type*} (S : Matrix n n F) (a b : n) : Matrix n n F :=
  of fun i j ↦ if i = a ∧ j = b then S b a else if i = b ∧ j = a then S a b else S i j

/-- The columns `S[·, c]` (index `some c`) and `S[·, j]` (index `some j`), together with the row
`S[c, ·]` turned into a column (index `none`). -/
def colv {F : Type*} (S : Matrix n n F) (c : n) : Option n → n → F
  | none => fun i ↦ S c i
  | some j => fun i ↦ S i j

/-- The column indices `none`, `some c` and `some j` for `j ∈ ψ`. -/
def colSet (c : n) (ψ : Finset n) : Set (Option n) :=
  {o | ∀ j, o = some j → j = c ∨ j ∈ ψ}

/-- The conclusion of the pair-swap theorem: the rows `{a, b} ∪ φ` of
`[S[·, c] | S[c, ·]ᵀ | S[·, ψ]]` have rank at most one. -/
def PairSwapConcl {F : Type*} [Mul F] (S : Matrix n n F) (a b c : n) (φ ψ : Finset n) : Prop :=
  Rank1On (fun i o ↦ colv S c o i) (↑(insert a (insert b φ))) (colSet c ψ)

/-- `S` is symmetric except in row and column `c` and at the pair `(a, b)`. -/
def SymmOff {F : Type*} (S : Matrix n n F) (a b c : n) : Prop :=
  ∀ i j, i ≠ c → j ≠ c → ¬ (i = a ∧ j = b) → ¬ (i = b ∧ j = a) → S i j = S j i

section Lemmas

variable {F K : Type*} {a b : n}

theorem swapPair_apply_of_ne {S : Matrix n n F} {i j : n} (h₁ : ¬ (i = a ∧ j = b))
    (h₂ : ¬ (i = b ∧ j = a)) : swapPair S a b i j = S i j := by
  simp [swapPair, h₁, h₂]

theorem swapPair_apply_left (S : Matrix n n F) : swapPair S a b a b = S b a := by
  simp [swapPair]

theorem swapPair_apply_right (S : Matrix n n F) (hab : a ≠ b) : swapPair S a b b a = S a b := by
  simp [swapPair, hab.symm]

theorem swapPair_map [Field F] [Field K] (S : Matrix n n F) (f : F →+* K) :
    (swapPair S a b).map f = swapPair (S.map f) a b := by
  ext i j
  simp only [swapPair, map_apply, of_apply]
  split_ifs <;> rfl

theorem swapPair_add_diagonal [Field F] (S : Matrix n n F) (hab : a ≠ b) (d : n → F) :
    swapPair (S + diagonal d) a b = swapPair S a b + diagonal d := by
  ext i j
  simp only [swapPair, add_apply, diagonal_apply, of_apply]
  split_ifs <;> grind

end Lemmas

universe u

/-- The base case `R = ∅`: the `3 × 3` principal minor on `{a, b, c}`. -/
theorem pairSwap_base {F : Type*} [Field F] {S : Matrix n n F} {a b c : n} (hab : a ≠ b)
    (hac : a ≠ c) (hbc : b ≠ c) (hne : S a b ≠ S b a)
    (h : S.PrincipalMinorEquivalent (swapPair S a b)) : PairSwapConcl S a b c ∅ ∅ := by
  have h3 := h {a, b, c}
  rw [det_principalSubmatrix_triple _ hab hac hbc, det_principalSubmatrix_triple _ hab hac hbc]
    at h3
  simp only [swapPair_apply_left, swapPair_apply_right _ hab] at h3
  rw [swapPair_apply_of_ne (by grind) (by grind), swapPair_apply_of_ne (by grind) (by grind),
    swapPair_apply_of_ne (by grind) (by grind), swapPair_apply_of_ne (by grind) (by grind),
    swapPair_apply_of_ne (by grind) (by grind), swapPair_apply_of_ne (by grind) (by grind),
    swapPair_apply_of_ne (by grind) (by grind)] at h3
  have key : S b c * S c a = S a c * S c b := by
    have : (S a b - S b a) * (S b c * S c a - S a c * S c b) = 0 := by linear_combination h3
    exact sub_eq_zero.1 ((mul_eq_zero.1 this).resolve_left (sub_ne_zero.2 hne))
  intro i hi k hk o ho o' ho'
  simp only [insert_empty_eq, coe_pair, Set.mem_insert_iff, Set.mem_singleton_iff] at hi hk
  have hoc (o : Option n) (ho : o ∈ colSet c ∅) : o = none ∨ o = some c := by
    rcases o with _ | j
    · exact .inl rfl
    · rcases ho j rfl with rfl | h
      · exact .inr rfl
      · simp at h
  rcases hoc o ho with rfl | rfl <;> rcases hoc o' ho' with rfl | rfl <;>
    rcases hi with rfl | rfl <;> rcases hk with rfl | rfl <;> simp only [colv] <;>
    first | ring | linear_combination key | linear_combination -key

/-- **The pair-swap theorem.** Let `S` be symmetric except in row and column `c` and at the pair
`(a, b)`, with `S a b ≠ S b a`, and let `S` and `swapPair S a b` have the same principal minors.
Then for any set `R` of indices other than `a, b, c` there is `φ ⊆ R` such that the rows
`{a, b} ∪ φ` of `[S[·, c] | S[c, ·]ᵀ | S[·, R \ φ]]` have rank at most one. -/
theorem pairSwap {a b c : n} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) (R : Finset n) :
    ∀ {F : Type u} [Field F] (S : Matrix n n F), a ∉ R → b ∉ R → c ∉ R → SymmOff S a b c →
      S a b ≠ S b a → S.PrincipalMinorEquivalent (swapPair S a b) →
      ∃ φ ⊆ R, PairSwapConcl S a b c φ (R \ φ) := by
  induction R using Finset.induction_on with
  | empty =>
    intro F _ S _ _ _ _ hne h
    exact ⟨∅, Finset.Subset.refl _, by simpa using pairSwap_base hab hac hbc hne h⟩
  | insert r R hrR ih =>
    intro F _ S ha hb hc hsym hne h
    simp only [mem_insert, not_or] at ha hb hc
    obtain ⟨har, ha⟩ := ha
    obtain ⟨hbr, hb⟩ := hb
    obtain ⟨hcr, hc⟩ := hc
    have hsr : ∀ i, i ≠ c → S i r = S r i := fun i hi ↦
      hsym i r hi (Ne.symm hcr) (fun h ↦ hbr h.2.symm) (fun h ↦ har h.2.symm)
    -- Adjoin a transcendental `t` to the entry `S r r`, then pivot at `r`.
    set ι : F →+* RatFunc F := RatFunc.C
    set t : RatFunc F := RatFunc.X
    have ht : ∀ x, ι x ≠ t := RatFunc.C_ne_X
    set S₁ : Matrix n n (RatFunc F) := S.map ι + diagonal (Pi.single r t) with hS₁
    have hS₁ij : ∀ i j, ¬ (i = r ∧ j = r) → S₁ i j = ι (S i j) := by
      intro i j hij
      simp only [S₁, add_apply, map_apply, diagonal_apply]
      split_ifs with h
      · subst h
        simp [show i ≠ r from fun h' ↦ hij ⟨h', h'⟩]
      · simp
    have hS₁rr : S₁ r r = ι (S r r) + t := by simp [S₁]
    have hd : S₁ r r ≠ 0 := by
      rw [hS₁rr]
      intro h0
      exact ht (-(S r r)) (by rw [map_neg]; linear_combination -h0)
    set S₂ := pivotAt S₁ r with hS₂
    have hS₂ij : ∀ i j, i ≠ r → j ≠ r →
        S₂ i j = ι (S i j) - ι (S i r) * ι (S r j) / (ι (S r r) + t) := by
      intro i j hi hj
      simp only [S₂, pivotAt, of_apply]
      rw [hS₁ij i j (fun h ↦ hi h.1), hS₁ij i r (fun h ↦ hi h.1), hS₁ij r j (fun h ↦ hj h.2),
        hS₁rr]
    -- The hypotheses for `S₂`, with `R` in place of `insert r R`.
    have hsym₂ : SymmOff S₂ a b c := by
      intro i j hi hj h₁ h₂
      by_cases hir : i = r
      · rw [hir, hS₂, pivotAt_row _ hd, pivotAt_col _ hd]
      by_cases hjr : j = r
      · rw [hjr, hS₂, pivotAt_row _ hd, pivotAt_col _ hd]
      rw [hS₂ij i j hir hjr, hS₂ij j i hjr hir, hsym i j hi hj h₁ h₂, hsr i hi, hsr j hj]
      ring
    have hne₂ : S₂ a b ≠ S₂ b a := by
      rw [hS₂ij a b har hbr, hS₂ij b a hbr har, hsr a hac, hsr b hbc]
      intro h0
      exact hne (ι.injective (by linear_combination h0))
    have e1 (i : n) : swapPair S₁ a b i r = S₁ i r :=
      swapPair_apply_of_ne (fun h ↦ hbr h.2.symm) (fun h ↦ har h.2.symm)
    have e2 (j : n) : swapPair S₁ a b r j = S₁ r j :=
      swapPair_apply_of_ne (fun h ↦ har h.1.symm) (fun h ↦ hbr h.1.symm)
    have hswap : swapPair S₂ a b = pivotAt (swapPair S₁ a b) r := by
      ext i j
      simp only [pivotAt, of_apply, e1, e2]
      have hab₁ : S₁ b r * S₁ r a = S₁ a r * S₁ r b := by
        rw [hS₁ij b r (fun h ↦ hbr h.1), hS₁ij r a (fun h ↦ har h.2),
          hS₁ij a r (fun h ↦ har h.1), hS₁ij r b (fun h ↦ hbr h.2), hsr a hac, hsr b hbc]
        ring
      by_cases h₁ : i = a ∧ j = b
      · obtain ⟨rfl, rfl⟩ := h₁
        rw [swapPair_apply_left, swapPair_apply_left]
        simp only [S₂, pivotAt, of_apply]
        rw [hab₁]
      by_cases h₂ : i = b ∧ j = a
      · obtain ⟨rfl, rfl⟩ := h₂
        rw [swapPair_apply_right _ hab, swapPair_apply_right _ hab]
        simp only [S₂, pivotAt, of_apply]
        rw [hab₁]
      rw [swapPair_apply_of_ne h₁ h₂, swapPair_apply_of_ne h₁ h₂]
      rfl
    have hd' : swapPair S₁ a b r r ≠ 0 := by rwa [e1]
    have hpme₁ : S₁.PrincipalMinorEquivalent (swapPair S₁ a b) := by
      have := (h.map ι).add_diagonal (Pi.single r t)
      rwa [swapPair_map, ← swapPair_add_diagonal _ hab] at this
    have hpme₂ : S₂.PrincipalMinorEquivalent (swapPair S₂ a b) := by
      intro α
      by_cases hrα : r ∈ α
      · rw [det_eq_zero_of_row_eq_zero ⟨r, hrα⟩ (fun j ↦ pivotAt_row _ hd _), hswap,
          det_eq_zero_of_row_eq_zero ⟨r, hrα⟩ (fun j ↦ pivotAt_row _ hd' _)]
      · apply mul_right_cancel₀ hd
        have h₁ := det_pivotAt S₁ r hd α hrα
        have h₂ := det_pivotAt (swapPair S₁ a b) r hd' α hrα
        rw [e1] at h₂
        rw [hswap]
        exact h₁.trans ((hpme₁ (insert r α)).trans h₂.symm)
    obtain ⟨φ, hφR, hφ⟩ := ih S₂ ha hb hc hsym₂ hne₂ hpme₂
    -- Translate the conclusion for `S₂` back to `S`.
    have hrows : ∀ i ∈ (insert a (insert b φ) : Finset n), i ≠ r ∧ i ≠ c := by
      intro i hi
      simp only [mem_insert] at hi
      rcases hi with rfl | rfl | hi
      · exact ⟨har, hac⟩
      · exact ⟨hbr, hbc⟩
      · exact ⟨fun h ↦ hrR (h ▸ hφR hi), fun h ↦ hc (h ▸ hφR hi)⟩
    have hcols : ∀ o ∈ colSet c (R \ φ), ∀ j, o = some j → j ≠ r := by
      intro o ho j hj
      rcases ho j hj with rfl | hj'
      · exact hcr
      · exact fun h ↦ hrR (h ▸ (mem_sdiff.1 hj').1)
    have htrans : ∀ i ∈ (insert a (insert b φ) : Finset n), ∀ o ∈ colSet c (R \ φ),
        colv S₂ c o i = ι (colv S c o i) - ι (S i r) * ι (colv S c o r) / (ι (S r r) + t) := by
      intro i hi o ho
      obtain ⟨hir, hic⟩ := hrows i hi
      rcases o with _ | j
      · simp only [colv]
        rw [hS₂ij c i hcr hir, hsr i hic]
        ring
      · simp only [colv]
        rw [hS₂ij i j hir (hcols _ ho j rfl)]
    set M : n → Option n → F := fun i o ↦ colv S c o i with hM
    have hm : ∀ i ∈ (↑(insert a (insert b φ)) : Set n), ∀ k ∈ (↑(insert a (insert b φ)) : Set n),
        ∀ o ∈ colSet c (R \ φ), ∀ o' ∈ colSet c (R \ φ),
        M i o * M k o' = M i o' * M k o ∧
          M i o * S k r * colv S c o' r + S i r * colv S c o r * M k o' =
            M i o' * S k r * colv S c o r + S i r * colv S c o' r * M k o := by
      intro i hi k hk o ho o' ho'
      have := hφ i hi k hk o ho o' ho'
      simp only at this
      rw [htrans i hi o ho, htrans k hk o' ho', htrans i hi o' ho', htrans k hk o ho] at this
      exact minor_split ι ht (S r r) _ _ _ _ _ _ _ _ this
    rcases rankOne_extend (M := M) (u := fun i ↦ S i r) (w := fun o ↦ colv S c o r)
        (fun i hi k hk o ho o' ho' ↦ (hm i hi k hk o ho o' ho').1)
        (fun i hi k hk o ho o' ho' ↦ (hm i hi k hk o ho o' ho').2) with hcol | hrow
    · -- `r` joins the column side
      refine ⟨φ, hφR.trans (subset_insert _ _), ?_⟩
      refine (Rank1On.insert_col (o₀ := some r)
        (fun i hi k hk o ho o' ho' ↦ (hm i hi k hk o ho o' ho').1) hcol).mono subset_rfl ?_
      intro o ho
      rcases o with _ | j
      · exact Or.inr fun j hj ↦ by cases hj
      · by_cases hjr : j = r
        · exact Or.inl (by rw [hjr])
        · refine Or.inr fun j' hj' ↦ ?_
          cases hj'
          rcases ho j rfl with h' | h'
          · exact .inl h'
          · simp only [mem_sdiff, mem_insert] at h'
            exact .inr (mem_sdiff.2 ⟨h'.1.resolve_left hjr, h'.2⟩)
    · -- `r` joins the row side
      refine ⟨insert r φ, insert_subset_insert r hφR, ?_⟩
      have hR : insert r R \ insert r φ = R \ φ := by
        ext x
        simp only [mem_sdiff, mem_insert]
        constructor
        · rintro ⟨h₁ | h₁, h₂⟩
          · exact absurd (.inl h₁) h₂
          · exact ⟨h₁, fun h ↦ h₂ (.inr h)⟩
        · rintro ⟨h₁, h₂⟩
          exact ⟨.inr h₁, by rintro (rfl | h) <;> [exact hrR h₁; exact h₂ h]⟩
      rw [PairSwapConcl, hR]
      refine (Rank1On.insert_row (i₀ := r)
        (fun i hi k hk o ho o' ho' ↦ (hm i hi k hk o ho o' ho').1) hrow).mono ?_ subset_rfl
      intro x hx
      simp only [coe_insert, Set.mem_insert_iff, mem_coe] at hx ⊢
      tauto

end PairSwap

end Loewy

end Matrix
