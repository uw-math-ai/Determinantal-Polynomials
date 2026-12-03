/-
Copyright (c) 2026 University of Washington Math AI Lab. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anders Lewis
-/
import Mathlib

/-!
# A counterexample family for Theorem 4.1 of arXiv:2309.00806v2

This formalizes Theorem 4.1 of the note *A Cut-Transpose Gap in a Claimed Characterization of
Principal-Minor Fibers*. The file depends only on Mathlib: the definitions it needs are restated
in the first section.

Let `ι` be a finite type with at least `4` elements, `a ≠ b` two of its elements, and `p ≠ q`
nonzero elements of a field `𝔽`. The matrix `cexA a b p q` has zero diagonal, `p` at `(a, b)`,
`q` at `(b, a)`, and `1` everywhere else. It is irreducible (`cexA_isIrred`), has the cut
`{a, b}` (`cexA_hasCut`), and is not diagonally equivalent to a symmetric matrix
(`cexA_not_isDiagEquivalentSymm`), even over a field extension
(`cexA_map_not_isDiagEquivalentSymm`). Yet every matrix with the same principal minors is
diagonally equivalent to it (`cexA_hasTrivialFiber`). So the `⇒` direction of Theorem 4.1 of
the preprint is false for every `n ≥ 4` over every field with at least three elements
(`not_theorem_4_1`, `not_hasTrivialFiber_iff`), and so is the claim its proof makes
(`not_theorem_4_1_proof_claim`). Example 4.2 of the note is `ex42`.

## Dictionary

| note | Lean |
|---|---|
| `B ∼DS A` | `DiagSimilar B A` |
| `B ∼DE A` | `DiagEquivalent B A` |
| `det A[S, S]` | `A.principalMinor S` |
| `F(A)` | `A.pmFiber` |
| `A ∈ D_F(n)` | `A.HasTrivialFiber` |
| `A` reducible | `A.IsReducible` |
| `A` irreducible | `A.IsIrred` |
| `X` is a cut of `A` | `A.HasCut X` |
| `A` diagonally equivalent to a symmetric matrix | `A.IsDiagEquivalentSymm` |
| `A_n(p, q)` | `cexA a b p q` |

## Proof outline for the fiber

The note's indices `1, 2` are `a, b` here, and its `j ≥ 3` is `j ∉ {a, b}`. Fix a third index
`c`, and let `B` be in the fiber of `A = cexA a b p q`.

1. (4.3) Minors of orders 1 and 2: `B` has zero diagonal and `B i j * B j i = A i j * A j i ≠ 0`
   for `i ≠ j`.
2. (4.6)–(4.8) Let `x = B a b * B b c * B c a` and `y = B a c * B c b * B b a` be the two
   `3`-cycle products on `{a, b, c}`. The `{a, b, c}` minor gives `x + y = p + q` and step 1
   gives `x * y = p * q`, so `x = p` or `x = q`. Transposing if needed, `x = p`. A diagonal
   similarity makes row `a` of `B` agree with `A` (4.4), and step 1 then forces column `a`. Now
   `x = p * B b c`, so `B b c = 1`.
3. (4.5) For distinct `i, j ∉ {a, b}`, the `{a, i, j}` minor gives `t + t⁻¹ = 2` for
   `t = B i j`, so `t = 1`.
4. (4.9) For `j ∉ {a, b, c}`, the `{b, c, j}` minor gives `r + r⁻¹ = 2` for `r = B b j`, so
   `B b j = 1 = B j b`.

The normalized matrix is then `A` itself.

After the normalization of step 2, the note's `r_j = b_{2j}` is `x / p` with `c = j`, so its
dichotomy `r_j ∈ {1, q/p}` is our `x ∈ {p, q}`. Unlike `r_j`, the cycle product `x` is unchanged
by diagonal similarity, and transposing `B` swaps `x` and `y`. So the second case of (4.10),
`B = D Aᵀ D⁻¹`, reduces to the first by transposing `B`.
-/

open Matrix

/-! ## Definitions

These follow the preprint's definitions, restated here so that the file depends only on Mathlib. -/

section Defs

variable {R n : Type*}

/-- The submatrix of `A` with rows in `S` and columns in `T`. -/
abbrev Matrix.finsetSubmatrix {m : Type*} (A : Matrix n m R) (S : Finset n) (T : Finset m) :
    Matrix S T R :=
  A.submatrix (↑) (↑)

/-- The principal submatrix `A[S, S]`. -/
abbrev Matrix.principalSubmatrix (A : Matrix n n R) (S : Finset n) : Matrix S S R :=
  A.finsetSubmatrix S S

/-- `A` is reducible: after permuting some rows and the corresponding columns, `A` is block upper
triangular with at least two diagonal blocks. The permutation sorts the indices by `b`, and
`A.BlockTriangular b` says `A i j = 0` whenever `b j < b i`; the diagonal blocks are the level
sets of `b`. -/
def Matrix.IsReducible [Zero R] (A : Matrix n n R) : Prop :=
  ∃ b : n → ℕ, (∃ i j, b i ≠ b j) ∧ A.BlockTriangular b

/-- `A` is irreducible: it is not reducible. -/
def Matrix.IsIrred [Zero R] (A : Matrix n n R) : Prop :=
  ¬ A.IsReducible

variable [Fintype n] [DecidableEq n]

/-- `A` has a cut at `X`: `2 ≤ |X| ≤ n - 2`, `rk A[X,Xᶜ] ≤ 1` and `rk A[Xᶜ,X] ≤ 1`. -/
def Matrix.HasCut [Field R] (A : Matrix n n R) (X : Finset n) : Prop :=
  2 ≤ X.card ∧ X.card ≤ Fintype.card n - 2 ∧
    (A.finsetSubmatrix X Xᶜ).rank ≤ 1 ∧
    (A.finsetSubmatrix Xᶜ X).rank ≤ 1

section CommSemiring

variable [CommSemiring R]

/-- Conjugacy by an invertible diagonal matrix: `M = D N D⁻¹`. -/
def Matrix.DiagSimilar (M N : Matrix n n R) : Prop :=
  ∃ d : n → Rˣ, M = diagonal (fun i ↦ (d i).val) * N * diagonal (fun i ↦ (d i)⁻¹.val)

/-- Diagonal similarity, allowing a transpose: `M = D N D⁻¹` or `M = D Nᵀ D⁻¹`. -/
def Matrix.DiagEquivalent (M N : Matrix n n R) : Prop :=
  DiagSimilar M N ∨ DiagSimilar M Nᵀ

theorem Matrix.DiagSimilar.refl (M : Matrix n n R) : DiagSimilar M M :=
  ⟨1, by simp⟩

theorem Matrix.DiagSimilar.symm {M N : Matrix n n R} (h : DiagSimilar M N) : DiagSimilar N M := by
  obtain ⟨d, rfl⟩ := h
  refine ⟨d⁻¹, ?_⟩
  ext i j
  simp [mul_assoc]

/-- Diagonal similarity is preserved by transpose (using the inverse diagonal). -/
theorem Matrix.DiagSimilar.transpose {M N : Matrix n n R} (h : DiagSimilar M N) :
    DiagSimilar Mᵀ Nᵀ := by
  obtain ⟨d, rfl⟩ := h
  refine ⟨d⁻¹, ?_⟩
  simp [transpose_mul, Matrix.mul_assoc]

end CommSemiring

section CommRing

variable [CommRing R]

/-- The principal minor `det A[S, S]`. -/
def Matrix.principalMinor (A : Matrix n n R) (S : Finset n) : R :=
  (A.principalSubmatrix S).det

/-- The principal minor map `φ : A ↦ (det A[S, S])_{S ⊆ [n]}`. -/
def Matrix.principalMinors (A : Matrix n n R) : Finset n → R := A.principalMinor

/-- The fiber of `A` under the principal minor map. -/
def Matrix.pmFiber (A : Matrix n n R) : Set (Matrix n n R) :=
  {B | B.principalMinors = A.principalMinors}

/-- The fiber of `A` is a single class up to diagonal equivalence. -/
def Matrix.HasTrivialFiber (A : Matrix n n R) : Prop :=
  ∀ B ∈ A.pmFiber, DiagEquivalent B A

/-- Diagonally equivalent matrices have the same principal minors. -/
theorem Matrix.DiagEquivalent.mem_pmFiber {A B : Matrix n n R}
    (h : DiagEquivalent B A) : B ∈ A.pmFiber := by
  rcases h with ⟨d, rfl⟩ | ⟨d, rfl⟩ <;> ext S <;>
    simp only [principalMinors, principalMinor]
  · have : (diagonal (fun i ↦ (d i).val) * A * diagonal (fun i ↦ (d i)⁻¹.val)).principalSubmatrix S
        = diagonal (fun i : S ↦ (d i).val) * A.principalSubmatrix S *
          diagonal (fun i : S ↦ (d i)⁻¹.val) := by
      ext i j; simp
    rw [this, det_mul, det_mul, det_diagonal, det_diagonal, mul_right_comm,
      ← Finset.prod_mul_distrib]
    simp
  · have : (diagonal (fun i ↦ (d i).val) * Aᵀ * diagonal (fun i ↦ (d i)⁻¹.val)).principalSubmatrix S
        = diagonal (fun i : S ↦ (d i).val) * (A.principalSubmatrix S)ᵀ *
          diagonal (fun i : S ↦ (d i)⁻¹.val) := by
      ext i j; simp
    rw [this, det_mul, det_mul, det_diagonal, det_diagonal, det_transpose, mul_right_comm,
      ← Finset.prod_mul_distrib]
    simp

/-- Diagonally similar matrices have the same principal minors. -/
theorem Matrix.DiagSimilar.mem_pmFiber {A B : Matrix n n R} (h : DiagSimilar B A) :
    B ∈ A.pmFiber :=
  DiagEquivalent.mem_pmFiber (Or.inl h)

/-- Condition (a) of the preprint's Theorem 4.1: `A` is diagonally equivalent to a symmetric
matrix. -/
def Matrix.IsDiagEquivalentSymm (A : Matrix n n R) : Prop :=
  ∃ S : Matrix n n R, S.IsSymm ∧ DiagEquivalent A S

/-- If `A` is diagonally equivalent to a symmetric `S`, then `A = D S D⁻¹` since `Sᵀ = S`, so the
products of entries around a `3`-cycle and around its reverse agree: both are `sᵢⱼ sⱼₖ sₖᵢ`. -/
theorem Matrix.IsDiagEquivalentSymm.cycle_eq {A : Matrix n n R} (h : A.IsDiagEquivalentSymm)
    (i j k : n) : A i j * A j k * A k i = A j i * A k j * A i k := by
  obtain ⟨S, hS, hA⟩ := h
  obtain ⟨d, rfl⟩ : DiagSimilar A S := by rwa [DiagEquivalent, hS.eq, or_self] at hA
  simp only [diagonal_mul, mul_diagonal, hS.apply i j, hS.apply j k, hS.apply k i]
  ring

end CommRing

end Defs

/-! ## Small determinants with zero diagonal -/

section ZeroDiag

variable {R : Type*} [CommRing R]

/-- A `2 × 2` determinant with zero diagonal: only the swap survives. -/
theorem Matrix.det_fin_two_of_diag_eq_zero (M : Matrix (Fin 2) (Fin 2) R)
    (h : ∀ i, M i i = 0) : M.det = -(M 0 1 * M 1 0) := by
  rw [det_fin_two, h 0, h 1]
  ring

/-- A `3 × 3` determinant with zero diagonal: the two `3`-cycles survive, both with sign `+`. -/
theorem Matrix.det_fin_three_of_diag_eq_zero (M : Matrix (Fin 3) (Fin 3) R)
    (h : ∀ i, M i i = 0) : M.det = M 0 1 * M 1 2 * M 2 0 + M 0 2 * M 2 1 * M 1 0 := by
  rw [det_fin_three, h 0, h 1, h 2]
  ring

end ZeroDiag

/-! ## Principal minors as determinants of `Fin k`-indexed submatrices -/

section Fiber

variable {R n : Type*} [CommRing R] [DecidableEq n]

/-- The principal minor on the image of an injective `f : Fin k → n` is `det A[f, f]`. -/
theorem Matrix.principalMinor_image_eq_det {k : ℕ} (A : Matrix n n R) {f : Fin k → n}
    (hf : Function.Injective f) :
    A.principalMinor (Finset.univ.image f) = (A.submatrix f f).det := by
  let e : Fin k ≃ Finset.univ.image f :=
    Equiv.ofBijective (fun i ↦ ⟨f i, Finset.mem_image_of_mem f (Finset.mem_univ i)⟩)
      ⟨fun i j h ↦ hf (congrArg Subtype.val h), fun ⟨x, hx⟩ ↦ by
        obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hx
        exact ⟨i, rfl⟩⟩
  rw [principalMinor, ← det_submatrix_equiv_self e]
  rfl

/-- Matrices in the same fiber have the same `det A[f, f]` for every injective `f`. -/
theorem Matrix.det_submatrix_eq_of_mem_pmFiber {A B : Matrix n n R} (hB : B ∈ A.pmFiber)
    {k : ℕ} {f : Fin k → n} (hf : Function.Injective f) :
    (B.submatrix f f).det = (A.submatrix f f).det := by
  rw [← B.principalMinor_image_eq_det hf, ← A.principalMinor_image_eq_det hf]
  exact congrFun hB _

/-- Lying in a fiber is transitive. -/
theorem Matrix.mem_pmFiber_trans {A B C : Matrix n n R} (hCB : C ∈ B.pmFiber)
    (hBA : B ∈ A.pmFiber) : C ∈ A.pmFiber :=
  Eq.trans hCB hBA

omit [DecidableEq n] in
theorem injective_vec_two {i j : n} (hij : i ≠ j) : Function.Injective ![i, j] := by
  intro x y h
  fin_cases x <;> fin_cases y <;> simp_all [eq_comm]

omit [DecidableEq n] in
theorem injective_vec_three {i j k : n} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    Function.Injective ![i, j, k] := by
  intro x y h
  fin_cases x <;> fin_cases y <;> simp_all [eq_comm]

omit [DecidableEq n] in
/-- With at least three indices, there is one besides `a` and `b`. -/
theorem exists_ne_ne [Fintype n] (hn : 3 ≤ Fintype.card n) (a b : n) : ∃ c, c ≠ a ∧ c ≠ b := by
  classical
  obtain ⟨c, -, hc⟩ := Finset.exists_mem_notMem_of_card_lt_card (s := {a, b})
    (t := Finset.univ) (by grind [Finset.card_univ, Finset.card_le_two])
  exact ⟨c, by simp_all⟩

end Fiber

/-! ## The counterexample -/

section Cex

variable {𝔽 ι : Type*} [Field 𝔽] [DecidableEq ι]

/-- The note's `A_n(p, q)`, with indices `1, 2` renamed `a, b`: zero diagonal, `p` at `(a, b)`,
`q` at `(b, a)`, and `1` everywhere else. -/
def cexA (a b : ι) (p q : 𝔽) : Matrix ι ι 𝔽 :=
  of fun i j ↦ if i = j then 0 else if i = a ∧ j = b then p else if i = b ∧ j = a then q else 1

variable {a b : ι} {p q : 𝔽}

@[simp]
theorem cexA_self (i : ι) : cexA a b p q i i = 0 := by
  simp [cexA]

theorem cexA_ab (hab : a ≠ b) : cexA a b p q a b = p := by
  simp [cexA, hab]

theorem cexA_ba (hab : a ≠ b) : cexA a b p q b a = q := by
  simp [cexA, hab, hab.symm]

/-- Entries in a column outside `{a, b}` are `1` off the diagonal. -/
theorem cexA_eq_one_of_col {i j : ι} (hij : i ≠ j) (hja : j ≠ a) (hjb : j ≠ b) :
    cexA a b p q i j = 1 := by
  simp [cexA, hij, hja, hjb]

/-- Entries in a row outside `{a, b}` are `1` off the diagonal. -/
theorem cexA_eq_one_of_row {i j : ι} (hij : i ≠ j) (hia : i ≠ a) (hib : i ≠ b) :
    cexA a b p q i j = 1 := by
  simp [cexA, hij, hia, hib]

theorem cexA_ne_zero (hp : p ≠ 0) (hq : q ≠ 0) {i j : ι} (hij : i ≠ j) :
    cexA a b p q i j ≠ 0 := by
  simp only [cexA, of_apply, hij, ↓reduceIte]
  split_ifs <;> simp [*]

/-- Example 4.2 of the note. -/
theorem ex42 :
    cexA (0 : Fin 4) 1 (2 : ℚ) 3 = !![0, 2, 1, 1; 3, 0, 1, 1; 1, 1, 0, 1; 1, 1, 1, 0] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [cexA]

/-! ### Irreducible, with a cut, not diagonally equivalent to a symmetric matrix -/

/-- (i) `cexA` is irreducible: every off-diagonal entry is nonzero, so if `cexA` is block
triangular for `f`, then `f i ≤ f j` for all `i ≠ j`, and `f` is constant. -/
theorem cexA_isIrred (hp : p ≠ 0) (hq : q ≠ 0) : (cexA a b p q).IsIrred := by
  rintro ⟨f, ⟨i, j, hij⟩, hf⟩
  have arc : ∀ {k l}, k ≠ l → f k ≤ f l := fun hkl ↦
    not_lt.1 fun hlt ↦ cexA_ne_zero hp hq hkl (hf hlt)
  have hij' := ne_of_apply_ne f hij
  exact hij (le_antisymm (arc hij') (arc hij'.symm))

/-- (i) `cexA` has the cut `{a, b}`: both cross-blocks consist of ones. -/
theorem cexA_hasCut [Fintype ι] (hab : a ≠ b) (hι : 4 ≤ Fintype.card ι) :
    (cexA a b p q).HasCut {a, b} := by
  have hcard : ({a, b} : Finset ι).card = 2 := Finset.card_pair hab
  refine ⟨hcard.ge, by rw [hcard]; omega, ?_, ?_⟩
  · rw [show (cexA a b p q).finsetSubmatrix {a, b} {a, b}ᶜ = vecMulVec 1 1 by
      ext ⟨i, hi⟩ ⟨j, hj⟩
      simp only [Finset.mem_insert, Finset.mem_singleton, Finset.mem_compl, not_or] at hi hj
      rcases hi with rfl | rfl
      · simp [cexA_eq_one_of_col (Ne.symm hj.1) hj.1 hj.2]
      · simp [cexA_eq_one_of_col (Ne.symm hj.2) hj.1 hj.2]]
    exact rank_vecMulVec_le _ _
  · rw [show (cexA a b p q).finsetSubmatrix {a, b}ᶜ {a, b} = vecMulVec 1 1 by
      ext ⟨i, hi⟩ ⟨j, hj⟩
      simp only [Finset.mem_insert, Finset.mem_singleton, Finset.mem_compl, not_or] at hi hj
      rcases hj with rfl | rfl
      · simp [cexA_eq_one_of_row hi.1 hi.1 hi.2]
      · simp [cexA_eq_one_of_row hi.2 hi.1 hi.2]]
    exact rank_vecMulVec_le _ _

/-- (ii) `cexA` is not diagonally equivalent to a symmetric matrix: around the `3`-cycle through a
third index `c`, the product of entries is `p` one way and `q` the other. -/
theorem cexA_not_isDiagEquivalentSymm [Fintype ι] (hab : a ≠ b) (hpq : p ≠ q)
    (hι : 3 ≤ Fintype.card ι) : ¬ (cexA a b p q).IsDiagEquivalentSymm := by
  obtain ⟨c, hca, hcb⟩ := exists_ne_ne hι a b
  refine fun h ↦ hpq ?_
  simpa [cexA_ab hab, cexA_ba hab, cexA_eq_one_of_col hcb.symm hca hcb,
    cexA_eq_one_of_row hcb hca hcb, cexA_eq_one_of_col hca.symm hca hcb,
    cexA_eq_one_of_row hca hca hcb] using h.cycle_eq a b c

/-- (ii) over a field extension, or along any other ring homomorphism out of `𝔽`. -/
theorem cexA_map_not_isDiagEquivalentSymm [Fintype ι] {K : Type*} [Field K] (f : 𝔽 →+* K)
    (hab : a ≠ b) (hpq : p ≠ q) (hι : 3 ≤ Fintype.card ι) :
    ¬ ((cexA a b p q).map f).IsDiagEquivalentSymm := by
  have : (cexA a b p q).map f = cexA a b (f p) (f q) := by
    ext i j
    simp only [cexA, map_apply, of_apply]
    split_ifs <;> simp
  rw [this]
  exact cexA_not_isDiagEquivalentSymm hab (f.injective.ne hpq) hι

namespace Cex

variable {B : Matrix ι ι 𝔽}

/-! ### Step 1, and the minor identities used in the later steps -/

/-- Order-1 minors: `B` has zero diagonal. -/
theorem diag_eq_zero (hB : B ∈ (cexA a b p q).pmFiber) (i : ι) : B i i = 0 := by
  have h := det_submatrix_eq_of_mem_pmFiber hB (f := ![i]) (fun x y _ ↦ Subsingleton.elim x y)
  rw [det_fin_one, det_fin_one] at h
  simpa using h

/-- Order-2 minors: `B i j * B j i = A i j * A j i`. -/
theorem minor_two (hB : B ∈ (cexA a b p q).pmFiber) {i j : ι} (hij : i ≠ j) :
    B i j * B j i = cexA a b p q i j * cexA a b p q j i := by
  have h := det_submatrix_eq_of_mem_pmFiber hB (injective_vec_two hij)
  rw [det_fin_two_of_diag_eq_zero _ fun x ↦ by simp [diag_eq_zero hB],
    det_fin_two_of_diag_eq_zero _ fun x ↦ by simp] at h
  simpa using h

/-- Order-3 minors: the two `3`-cycle products on `{i, j, k}` have the same sum as in `A`. -/
theorem minor_three (hB : B ∈ (cexA a b p q).pmFiber) {i j k : ι} (hij : i ≠ j) (hik : i ≠ k)
    (hjk : j ≠ k) :
    B i j * B j k * B k i + B i k * B k j * B j i =
      cexA a b p q i j * cexA a b p q j k * cexA a b p q k i +
        cexA a b p q i k * cexA a b p q k j * cexA a b p q j i := by
  have h := det_submatrix_eq_of_mem_pmFiber hB (injective_vec_three hij hik hjk)
  rw [det_fin_three_of_diag_eq_zero _ fun x ↦ by simp [diag_eq_zero hB],
    det_fin_three_of_diag_eq_zero _ fun x ↦ by simp] at h
  simpa using h

/-- (4.5) and (4.9): `t + t⁻¹ = 2` forces `t = 1`, since `(t - 1)² = 0`. -/
theorem eq_one_of_add_eq_two {t s : 𝔽} (h₁ : t + s = 2) (h₂ : t * s = 1) : t = 1 := by
  have : (t - 1) ^ 2 = 0 := by linear_combination t * h₁ - h₂
  exact sub_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 this)

/-! ### Steps 2–4 -/

/-- End of step 2, then steps 3 and 4: once row `a` of `C` agrees with `A` and `C b c = 1`,
`C = A`. -/
theorem eq_cexA_of_normalized {c : ι} {C : Matrix ι ι 𝔽} (hC : C ∈ (cexA a b p q).pmFiber)
    (hp : p ≠ 0) (hq : q ≠ 0) (hab : a ≠ b) (hca : c ≠ a) (hcb : c ≠ b)
    (hrow : ∀ j, C a j = cexA a b p q a j) (hbc : C b c = 1) : C = cexA a b p q := by
  -- Step 2: step 1 forces column `a`.
  have hcol : ∀ j, C j a = cexA a b p q j a := by
    intro j
    by_cases hja : j = a
    · subst hja
      simp [diag_eq_zero hC]
    · have h := minor_two hC (Ne.symm hja)
      rw [hrow] at h
      exact mul_left_cancel₀ (cexA_ne_zero hp hq (Ne.symm hja)) h
  -- Step 3: the `{a, i, j}` minor.
  have hout : ∀ i j, i ≠ a → i ≠ b → j ≠ a → j ≠ b → i ≠ j → C i j = 1 := by
    intro i j hia hib hja hjb hij
    have h := minor_three hC (Ne.symm hia) (Ne.symm hja) hij
    rw [hrow, hrow, hcol, hcol, cexA_eq_one_of_col hia.symm hia hib,
      cexA_eq_one_of_col hja.symm hja hjb, cexA_eq_one_of_row hia hia hib,
      cexA_eq_one_of_row hja hja hjb, cexA_eq_one_of_col hij hja hjb,
      cexA_eq_one_of_col hij.symm hia hib] at h
    exact eq_one_of_add_eq_two (s := C j i) (by linear_combination h) (by
      simpa [cexA_eq_one_of_col hij hja hjb, cexA_eq_one_of_col hij.symm hia hib] using
        minor_two hC hij)
  have hcb' : C c b = 1 := by
    simpa [hbc, cexA_eq_one_of_col hcb.symm hca hcb, cexA_eq_one_of_row hcb hca hcb] using
      minor_two hC hcb.symm
  -- Step 4: the `{b, c, j}` minor.
  have hrowb : ∀ j, j ≠ a → j ≠ b → C b j = 1 := by
    intro j hja hjb
    by_cases hjc : j = c
    · subst hjc
      exact hbc
    have h := minor_three hC hcb.symm (Ne.symm hjb) (Ne.symm hjc)
    rw [hbc, hcb', hout c j hca hcb hja hjb (Ne.symm hjc), hout j c hja hjb hca hcb hjc,
      cexA_eq_one_of_col hcb.symm hca hcb, cexA_eq_one_of_row hcb hca hcb,
      cexA_eq_one_of_col hjb.symm hja hjb, cexA_eq_one_of_row hjb hja hjb,
      cexA_eq_one_of_col (Ne.symm hjc) hja hjb, cexA_eq_one_of_row hjc hja hjb] at h
    exact eq_one_of_add_eq_two (s := C j b) (by linear_combination h) (by
      simpa [cexA_eq_one_of_col hjb.symm hja hjb, cexA_eq_one_of_row hjb hja hjb] using
        minor_two hC hjb.symm)
  have hcolb : ∀ j, j ≠ a → j ≠ b → C j b = 1 := by
    intro j hja hjb
    simpa [hrowb j hja hjb, cexA_eq_one_of_col hjb.symm hja hjb, cexA_eq_one_of_row hjb hja hjb]
      using minor_two hC hjb.symm
  ext i j
  by_cases hij : i = j
  · subst hij
    simp [diag_eq_zero hC]
  by_cases hia : i = a
  · rw [hia]
    exact hrow j
  by_cases hja : j = a
  · rw [hja]
    exact hcol i
  by_cases hib : i = b
  · rw [hib] at hij ⊢
    rw [hrowb j hja (Ne.symm hij), cexA_eq_one_of_col hij hja (Ne.symm hij)]
  by_cases hjb : j = b
  · rw [hjb] at hij ⊢
    rw [hcolb i hia hib, cexA_eq_one_of_row hij hia hib]
  rw [hout i j hia hib hja hjb hij, cexA_eq_one_of_row hij hia hib]

/-- Step 2: if the cycle `a → b → c → a` has product `p`, as in `A`, then `B` is diagonally
similar to `A`. -/
theorem diagSimilar_of_cycle [Fintype ι] {c : ι} (hB : B ∈ (cexA a b p q).pmFiber) (hp : p ≠ 0)
    (hq : q ≠ 0) (hab : a ≠ b) (hca : c ≠ a) (hcb : c ≠ b) (hcyc : B a b * B b c * B c a = p) :
    DiagSimilar B (cexA a b p q) := by
  -- Row `a` of `B` has no zeros off the diagonal, by step 1.
  have hBa : ∀ j, j ≠ a → B a j ≠ 0 := fun j hja ↦ left_ne_zero_of_mul <| by
    rw [minor_two hB (Ne.symm hja)]
    exact mul_ne_zero (cexA_ne_zero hp hq (Ne.symm hja)) (cexA_ne_zero hp hq hja)
  -- Normalize row `a`: `d_a = 1` and `d_j = B a j / A a j`.
  let d : ι → 𝔽 := fun j ↦ if j = a then 1 else B a j / cexA a b p q a j
  have hd : ∀ j, d j ≠ 0 := by
    intro j
    by_cases hja : j = a
    · simp [d, hja]
    · simp [d, hja, hBa j hja, cexA_ne_zero hp hq (Ne.symm hja)]
  let u : ι → 𝔽ˣ := fun i ↦ Units.mk0 (d i) (hd i)
  let C := diagonal (fun i ↦ (u i).val) * B * diagonal (fun i ↦ (u i)⁻¹.val)
  have hCB : DiagSimilar C B := ⟨u, rfl⟩
  have hC : C ∈ (cexA a b p q).pmFiber := mem_pmFiber_trans hCB.mem_pmFiber hB
  have hCij : ∀ i j, C i j = d i * B i j * (d j)⁻¹ := fun i j ↦ by
    simp [C, u]
  have hrow : ∀ j, C a j = cexA a b p q a j := by
    intro j
    by_cases hja : j = a
    · subst hja
      simp [hCij, diag_eq_zero hB]
    · rw [hCij]
      simp only [d, hja, ↓reduceIte]
      field_simp [hBa j hja, cexA_ne_zero hp hq (Ne.symm hja)]
  -- `C b c = B a b * B b c / (p * B a c)`, and `B a b * B b c = p / B c a = p * B a c`.
  have hbc : C b c = 1 := by
    have h := minor_two hB hca
    rw [cexA_eq_one_of_row hca hca hcb, cexA_eq_one_of_col hca.symm hca hcb] at h
    rw [hCij]
    simp only [d, hab.symm, hca, ↓reduceIte, cexA_ab hab, cexA_eq_one_of_col hca.symm hca hcb]
    field_simp [hBa b hab.symm, hBa c hca]
    linear_combination B a c * hcyc - B a b * B b c * h
  have hCA : C = cexA a b p q := eq_cexA_of_normalized hC hp hq hab hca hcb hrow hbc
  rw [hCA] at hCB
  exact hCB.symm

end Cex

open Cex in
/-- (iii) The fiber of `cexA` is a single diagonal-equivalence class. This needs neither `p ≠ q`
nor the cut. -/
theorem cexA_hasTrivialFiber [Fintype ι] (hp : p ≠ 0) (hq : q ≠ 0) (hab : a ≠ b)
    (hι : 3 ≤ Fintype.card ι) :
    (cexA a b p q).HasTrivialFiber := by
  obtain ⟨c, hca, hcb⟩ := exists_ne_ne hι a b
  intro B hB
  -- Step 2: the cycle products `x` and `y` on `{a, b, c}` have sum `p + q` and product `p * q`.
  have hsum : B a b * B b c * B c a + B a c * B c b * B b a = p + q := by
    simpa [cexA_ab hab, cexA_ba hab, cexA_eq_one_of_col hcb.symm hca hcb,
      cexA_eq_one_of_row hcb hca hcb, cexA_eq_one_of_col hca.symm hca hcb,
      cexA_eq_one_of_row hca hca hcb] using minor_three hB hab hca.symm hcb.symm
  have hab' := minor_two hB hab
  have hbc' := minor_two hB hcb.symm
  have hca' := minor_two hB hca
  rw [cexA_ab hab, cexA_ba hab] at hab'
  rw [cexA_eq_one_of_col hcb.symm hca hcb, cexA_eq_one_of_row hcb hca hcb] at hbc'
  rw [cexA_eq_one_of_row hca hca hcb, cexA_eq_one_of_col hca.symm hca hcb] at hca'
  have hx : (B a b * B b c * B c a - p) * (B a b * B b c * B c a - q) = 0 := by
    linear_combination (B a b * B b c * B c a) * hsum -
      (B b c * B c b) * (B c a * B a c) * hab' - p * q * (B c a * B a c) * hbc' - p * q * hca'
  rcases mul_eq_zero.1 hx with hx | hx
  · exact Or.inl (diagSimilar_of_cycle hB hp hq hab hca hcb (sub_eq_zero.1 hx))
  · -- Then `y = p`, and `y` is the cycle product `x` of `Bᵀ`.
    have hBt : Bᵀ ∈ (cexA a b p q).pmFiber :=
      mem_pmFiber_trans (DiagEquivalent.mem_pmFiber (Or.inr (DiagSimilar.refl Bᵀ))) hB
    have hcyc : Bᵀ a b * Bᵀ b c * Bᵀ c a = p := by
      simp only [transpose_apply]
      linear_combination hsum - hx
    exact Or.inr (by simpa using (diagSimilar_of_cycle hBt hp hq hab hca hcb hcyc).transpose)

/-! ### Theorem 4.1 of the preprint fails -/

/-- **Theorem 4.1 (`⇒`) of the preprint is false** for `n ≥ 4` over every field with at least
three elements: `cexA ∈ 𝒟(n)`, but it is not diagonally equivalent to a symmetric matrix and it
has a cut. This does not use the definition of irreducibility. -/
theorem not_theorem_4_1 [Fintype ι] (hι : 4 ≤ Fintype.card ι)
    (h𝔽 : ∃ p q : 𝔽, p ≠ 0 ∧ q ≠ 0 ∧ p ≠ q) :
    ¬ ∀ A : Matrix ι ι 𝔽,
      A.HasTrivialFiber → A.IsIrred ∧ (A.IsDiagEquivalentSymm ∨ ∀ X, ¬ A.HasCut X) := by
  obtain ⟨p, q, hp, hq, hpq⟩ := h𝔽
  obtain ⟨a, b, hab⟩ := Fintype.exists_pair_of_one_lt_card (by omega : 1 < Fintype.card ι)
  exact fun h ↦ (h (cexA a b p q) (cexA_hasTrivialFiber hp hq hab (by omega))).2.elim
    (cexA_not_isDiagEquivalentSymm hab hpq (by omega)) (· _ (cexA_hasCut hab hι))

/-- In particular Theorem 4.1 of the preprint is false. -/
theorem not_hasTrivialFiber_iff [Fintype ι] (hι : 4 ≤ Fintype.card ι)
    (h𝔽 : ∃ p q : 𝔽, p ≠ 0 ∧ q ≠ 0 ∧ p ≠ q) :
    ¬ ∀ A : Matrix ι ι 𝔽,
      A.HasTrivialFiber ↔ A.IsIrred ∧ (A.IsDiagEquivalentSymm ∨ ∀ X, ¬ A.HasCut X) :=
  fun h ↦ not_theorem_4_1 hι h𝔽 fun A ↦ (h A).1

/-- The claim made in the proof of Theorem 4.1 (`⇒`) of the preprint is false: the proof argues
that an irreducible matrix with a cut that is not diagonally equivalent to a symmetric matrix has
a nontrivial fiber, and `cexA` is such a matrix with a trivial fiber. -/
theorem not_theorem_4_1_proof_claim [Fintype ι] (hι : 4 ≤ Fintype.card ι)
    (h𝔽 : ∃ p q : 𝔽, p ≠ 0 ∧ q ≠ 0 ∧ p ≠ q) :
    ¬ ∀ A : Matrix ι ι 𝔽,
      A.IsIrred → (∃ X, A.HasCut X) → ¬ A.IsDiagEquivalentSymm → ¬ A.HasTrivialFiber := by
  obtain ⟨p, q, hp, hq, hpq⟩ := h𝔽
  obtain ⟨a, b, hab⟩ := Fintype.exists_pair_of_one_lt_card (by omega : 1 < Fintype.card ι)
  exact fun h ↦ h (cexA a b p q) (cexA_isIrred hp hq) ⟨_, cexA_hasCut hab hι⟩
    (cexA_not_isDiagEquivalentSymm hab hpq (by omega)) (cexA_hasTrivialFiber hp hq hab (by omega))

/-- Example 4.2: the `4 × 4` rational matrix `ex42` refutes Theorem 4.1. -/
example : ¬ ∀ A : Matrix (Fin 4) (Fin 4) ℚ,
    A.HasTrivialFiber → A.IsIrred ∧ (A.IsDiagEquivalentSymm ∨ ∀ X, ¬ A.HasCut X) :=
  not_theorem_4_1 (by simp) ⟨2, 3, by norm_num, by norm_num, by norm_num⟩

end Cex
