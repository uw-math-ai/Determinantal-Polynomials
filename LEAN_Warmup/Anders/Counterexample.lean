/-
Copyright (c) 2026 University of Washington Math AI Lab. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anders Lewis
-/
import Mathlib

/-!
# A counterexample to Theorem 4.1 of arXiv:2309.00806v2

The file depends only on Mathlib (checked with Lean `v4.35.0` and Mathlib `v4.35.0`): the
definitions it needs are restated in the first section.

The tadpole matrix
```
⎡0 1 0 0⎤
⎢0 0 1 0⎥
⎢1 0 0 1⎥
⎣0 0 1 0⎦
```
with arcs `0 → 1 → 2 → 0` and `2 ⇄ 3` is irreducible (`cexA_isIrred`), has the cut `{0, 1}`
(`cexA_hasCut`) and is not diagonally equivalent to a symmetric matrix
(`cexA_not_isDiagEquivalentSymm`). Yet every matrix with the same principal minors is
diagonally equivalent to it (`cexA_hasTrivialFiber`). So the `⇒` direction of Theorem 4.1 is
false over every field (`not_theorem_4_1`, `not_hasTrivialFiber_iff`), and so is the claim its
proof makes (`not_theorem_4_1_proof_claim`). The paper labels its proof of this direction `(⇐)`.

## Dictionary

| paper | Lean |
|---|---|
| `A = DBD⁻¹` | `DiagSimilar A B` |
| `A = DBD⁻¹` or `A = DBᵀD⁻¹` | `DiagEquivalent A B` |
| `A_S` | `A.principalMinor S` |
| fiber of `A` under the principal minor map | `A.pmFiber` |
| `A ∈ 𝒟(n)` | `A.HasTrivialFiber` |
| `A` reducible | `A.IsReducible` |
| `A` irreducible | `A.IsIrred` |
| `A` has a cut `X` | `A.HasCut X` |
| `A` diagonally equivalent to a symmetric matrix | `A.IsDiagEquivalentSymm` |

## Proof outline for the fiber

Indices are `0`-based, so the hand proof's `bᵢⱼ` is `B (i - 1) (j - 1)` here. Let `B` be in the
fiber.

1. Minors of orders 1 and 2: `B` has zero diagonal, `B 2 3 * B 3 2 = 1`, and `B i j * B j i = 0`
   for every other pair.
2. The `{0, 1, 2}` minor is `B 0 1 * B 1 2 * B 2 0 + B 0 2 * B 2 1 * B 1 0 = 1`. Transposing if
   needed, the first product is nonzero, and step 1 kills the reverse edges. A diagonal similarity
   sets `B 0 1 = B 1 2 = B 2 3 = 1`, which forces `B 2 0 = B 3 2 = 1`.
3. The `{0, 2, 3}` and `{1, 2, 3}` minors are now `B 0 3` and `B 3 1`, so both vanish.
4. The `{0, 1, 3}` minor is `B 1 3 * B 3 0` and `det B = -(B 1 3 + B 3 0)`, so both vanish.

The normalized matrix is then `cexA` itself.
-/

open Matrix

/-! ## Definitions

These are restated here so that the file depends only on Mathlib. -/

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

/-- Condition (a) of Theorem 4.1: `A` is diagonally equivalent to a symmetric matrix. -/
def Matrix.IsDiagEquivalentSymm (A : Matrix n n R) : Prop :=
  ∃ S : Matrix n n R, S.IsSymm ∧ DiagEquivalent A S

end CommRing

end Defs

/-! ## Determinants with zero diagonal

Only derangements contribute to the Leibniz expansion. -/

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

/-- A `4 × 4` determinant with zero diagonal: the nine derangements survive. The three products
of two `2`-cycles have sign `+` and the six `4`-cycles have sign `-`. -/
theorem Matrix.det_fin_four_of_diag_eq_zero (M : Matrix (Fin 4) (Fin 4) R)
    (h : ∀ i, M i i = 0) :
    M.det = M 0 1 * M 1 0 * M 2 3 * M 3 2 + M 0 2 * M 2 0 * M 1 3 * M 3 1 +
        M 0 3 * M 3 0 * M 1 2 * M 2 1 -
      (M 0 1 * M 1 2 * M 2 3 * M 3 0 + M 0 1 * M 1 3 * M 3 2 * M 2 0 +
        M 0 2 * M 2 1 * M 1 3 * M 3 0 + M 0 2 * M 2 3 * M 3 1 * M 1 0 +
        M 0 3 * M 3 1 * M 1 2 * M 2 0 + M 0 3 * M 3 2 * M 2 1 * M 1 0) := by
  rw [det_succ_row_zero]
  simp [Fin.sum_univ_succ, det_fin_three, Fin.succAbove, h]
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

end Fiber

/-! ## The counterexample -/

section Cex

variable {𝔽 : Type*} [Field 𝔽]

/-- The tadpole matrix, with arcs `0 → 1 → 2 → 0` and `2 ⇄ 3`. -/
def cexA : Matrix (Fin 4) (Fin 4) 𝔽 :=
  !![0, 1, 0, 0; 0, 0, 1, 0; 1, 0, 0, 1; 0, 0, 1, 0]

theorem cexA_diag (i : Fin 4) : (cexA : Matrix (Fin 4) (Fin 4) 𝔽) i i = 0 := by
  fin_cases i <;> rfl

/-! ### Irreducible, with a cut, not diagonally equivalent to a symmetric matrix -/

/-- `cexA` is irreducible: if `cexA` is block triangular for `b`, then each nonzero entry
`cexA i j` forces `b i ≤ b j`. The cycle `0 → 1 → 2 → 0` and the arcs `2 ⇄ 3` then force `b` to
be constant, so there is only one diagonal block. -/
theorem cexA_isIrred : (cexA : Matrix (Fin 4) (Fin 4) 𝔽).IsIrred := by
  rintro ⟨b, ⟨i, j, hij⟩, hb⟩
  have arc : ∀ i j, cexA i j ≠ (0 : 𝔽) → b i ≤ b j := fun i j h ↦ not_lt.1 fun hlt ↦ h (hb hlt)
  have h01 := arc 0 1 (by simp [cexA])
  have h12 := arc 1 2 (by simp [cexA])
  have h20 := arc 2 0 (by simp [cexA])
  have h23 := arc 2 3 (by simp [cexA])
  have h32 := arc 3 2 (by simp [cexA])
  have hb0 : ∀ k, b k = b 0 := by
    intro k
    fin_cases k
    exacts [rfl, le_antisymm (h12.trans h20) h01, le_antisymm h20 (h01.trans h12),
      le_antisymm (h32.trans h20) (h01.trans (h12.trans h23))]
  exact hij ((hb0 i).trans (hb0 j).symm)

/-- `cexA` has the cut `{0, 1}`: each off-diagonal block has a single nonzero entry, `cexA 1 2`
and `cexA 2 0`, so it is an outer product. -/
theorem cexA_hasCut : (cexA : Matrix (Fin 4) (Fin 4) 𝔽).HasCut {0, 1} := by
  refine ⟨by decide, by decide, ?_, ?_⟩
  · rw [show (cexA : Matrix (Fin 4) (Fin 4) 𝔽).finsetSubmatrix {0, 1} {0, 1}ᶜ =
        vecMulVec (fun i : ({0, 1} : Finset (Fin 4)) ↦ cexA ↑i 2)
          (fun j : ({0, 1}ᶜ : Finset (Fin 4)) ↦ if (j : Fin 4) = 2 then 1 else 0) by
      ext ⟨i, hi⟩ ⟨j, hj⟩
      revert hi hj
      fin_cases i <;> fin_cases j <;> simp [cexA, vecMulVec_apply]]
    exact rank_vecMulVec_le _ _
  · rw [show (cexA : Matrix (Fin 4) (Fin 4) 𝔽).finsetSubmatrix {0, 1}ᶜ {0, 1} =
        vecMulVec (fun i : ({0, 1}ᶜ : Finset (Fin 4)) ↦ cexA ↑i 0)
          (fun j : ({0, 1} : Finset (Fin 4)) ↦ if (j : Fin 4) = 0 then 1 else 0) by
      ext ⟨i, hi⟩ ⟨j, hj⟩
      revert hi hj
      fin_cases i <;> fin_cases j <;> simp [cexA, vecMulVec_apply]]
    exact rank_vecMulVec_le _ _

/-- `cexA` is not diagonally equivalent to a symmetric matrix: since `Sᵀ = S`, both cases give
`cexA = D S D⁻¹`, so `d₁ s₁₀ d₀⁻¹ = 0` and `d₀ s₀₁ d₁⁻¹ = 1`, but `s₀₁ = s₁₀`. -/
theorem cexA_not_isDiagEquivalentSymm :
    ¬ (cexA : Matrix (Fin 4) (Fin 4) 𝔽).IsDiagEquivalentSymm := by
  rintro ⟨S, hS, hA⟩
  obtain ⟨d, hd⟩ : DiagSimilar cexA S := by rwa [DiagEquivalent, hS.eq, or_self] at hA
  have h10 : S 1 0 = 0 := by simpa [cexA] using (congrFun₂ hd 1 0).symm
  simpa [cexA, hS.apply 1 0, h10] using congrFun₂ hd 0 1

namespace Cex

variable {B : Matrix (Fin 4) (Fin 4) 𝔽}

/-! ### Step 1, and the minor identities used in the later steps -/

/-- Order-1 minors: `B` has zero diagonal. -/
theorem diag_eq_zero (hB : B ∈ cexA.pmFiber) (i : Fin 4) : B i i = 0 := by
  have h := det_submatrix_eq_of_mem_pmFiber hB (f := ![i]) (fun a b _ ↦ Subsingleton.elim a b)
  rw [det_fin_one, det_fin_one] at h
  simpa [cexA_diag] using h

/-- Order-2 minors: `B i j * B j i = cexA i j * cexA j i`. -/
theorem minor_two (hB : B ∈ cexA.pmFiber) {i j : Fin 4} (hf : Function.Injective ![i, j]) :
    B i j * B j i = cexA i j * cexA j i := by
  have h := det_submatrix_eq_of_mem_pmFiber hB hf
  rw [det_fin_two_of_diag_eq_zero _ fun a ↦ by simp [diag_eq_zero hB],
    det_fin_two_of_diag_eq_zero _ fun a ↦ by simp [cexA_diag]] at h
  simpa using h

/-- Order-3 minors: the two `3`-cycle products on `{i, j, k}` have the same sum as in `cexA`. -/
theorem minor_three (hB : B ∈ cexA.pmFiber) {i j k : Fin 4}
    (hf : Function.Injective ![i, j, k]) :
    B i j * B j k * B k i + B i k * B k j * B j i =
      cexA i j * cexA j k * cexA k i + cexA i k * cexA k j * cexA j i := by
  have h := det_submatrix_eq_of_mem_pmFiber hB hf
  rw [det_fin_three_of_diag_eq_zero _ fun a ↦ by simp [diag_eq_zero hB],
    det_fin_three_of_diag_eq_zero _ fun a ↦ by simp [cexA_diag]] at h
  simpa using h

/-- The order-4 minor: `det B = det cexA = 0`. -/
theorem det_eq_zero (hB : B ∈ cexA.pmFiber) : B.det = 0 := by
  have h := det_submatrix_eq_of_mem_pmFiber hB (f := id) Function.injective_id
  rw [submatrix_id_id, submatrix_id_id] at h
  rw [h, det_fin_four_of_diag_eq_zero _ cexA_diag]
  simp [cexA]

/-! ### Steps 2–4 -/

/-- End of step 2, then steps 3 and 4: once `C 0 1 = C 1 2 = C 2 3 = 1` and the reverse edges
of the `3`-cycle vanish, `C = cexA`. -/
theorem eq_cexA_of_normalized {C : Matrix (Fin 4) (Fin 4) 𝔽} (hC : C ∈ cexA.pmFiber)
    (h01 : C 0 1 = 1) (h12 : C 1 2 = 1) (h23 : C 2 3 = 1)
    (h10 : C 1 0 = 0) (h21 : C 2 1 = 0) (h02 : C 0 2 = 0) : C = cexA := by
  -- Step 2: the cycle products `C 0 1 * C 1 2 * C 2 0` and `C 2 3 * C 3 2` are `1`.
  have h20 : C 2 0 = 1 := by
    simpa [cexA, h01, h12, h10, h21, h02] using
      minor_three hC (i := 0) (j := 1) (k := 2) (by decide)
  have h32 : C 3 2 = 1 := by
    simpa [cexA, h23] using minor_two hC (i := 2) (j := 3) (by decide)
  -- Step 3: the `{0, 2, 3}` and `{1, 2, 3}` minors are `C 0 3` and `C 3 1`.
  have h03 : C 0 3 = 0 := by
    simpa [cexA, h02, h32, h20] using minor_three hC (i := 0) (j := 2) (k := 3) (by decide)
  have h31 : C 3 1 = 0 := by
    simpa [cexA, h12, h23, h21] using minor_three hC (i := 1) (j := 2) (k := 3) (by decide)
  -- Step 4: the `{0, 1, 3}` minor is `C 1 3 * C 3 0`, and only the `4`-cycles
  -- `0 → 1 → 2 → 3 → 0` and `0 → 1 → 3 → 2 → 0` survive in `det C`.
  have hm : C 1 3 * C 3 0 = 0 := by
    simpa [cexA, h01, h03, h10] using minor_three hC (i := 0) (j := 1) (k := 3) (by decide)
  have hdet := det_eq_zero hC
  rw [det_fin_four_of_diag_eq_zero _ (diag_eq_zero hC)] at hdet
  simp only [h01, h12, h23, h20, h32, h10, h21, h02, h03, h31] at hdet
  have h30 : C 3 0 = 0 := pow_eq_zero_iff two_ne_zero |>.1 <| by
    linear_combination -C 3 0 * hdet - hm
  have h13 : C 1 3 = 0 := by
    linear_combination -hdet - h30
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [cexA, diag_eq_zero hC, h01, h12, h23, h20, h32, h10, h21, h02, h03, h31, h13, h30]

/-- Step 2: if the cycle `0 → 1 → 2 → 0` is present, then `B` is diagonally similar to `cexA`. -/
theorem diagSimilar_of_cycle (hB : B ∈ cexA.pmFiber) (hcyc : B 0 1 * B 1 2 * B 2 0 ≠ 0) :
    DiagSimilar B cexA := by
  -- The three cycle edges are nonzero, so step 1 kills their reverses.
  have h01 : B 0 1 ≠ 0 := left_ne_zero_of_mul (left_ne_zero_of_mul hcyc)
  have h12 : B 1 2 ≠ 0 := right_ne_zero_of_mul (left_ne_zero_of_mul hcyc)
  have h20 : B 2 0 ≠ 0 := right_ne_zero_of_mul hcyc
  have h10 : B 1 0 = 0 := by simpa [cexA, h01] using minor_two hB (i := 0) (j := 1) (by decide)
  have h21 : B 2 1 = 0 := by simpa [cexA, h12] using minor_two hB (i := 1) (j := 2) (by decide)
  have h02 : B 0 2 = 0 := by simpa [cexA, h20] using minor_two hB (i := 2) (j := 0) (by decide)
  have h23 : B 2 3 ≠ 0 :=
    left_ne_zero_of_mul_eq_one (by simpa [cexA] using minor_two hB (i := 2) (j := 3) (by decide))
  -- Normalize `B 0 1 = B 1 2 = B 2 3 = 1`: `d₃ = 1`, `d₂ = 1 / b₂₃`, `d₁ = d₂ / b₁₂`,
  -- `d₀ = d₁ / b₀₁`.
  let d : Fin 4 → 𝔽 := ![(B 2 3)⁻¹ / B 1 2 / B 0 1, (B 2 3)⁻¹ / B 1 2, (B 2 3)⁻¹, 1]
  have hd : ∀ i, d i ≠ 0 := by
    intro i
    fin_cases i <;> simp [d, h01, h12, h23]
  let u : Fin 4 → 𝔽ˣ := fun i ↦ Units.mk0 (d i) (hd i)
  let C := diagonal (fun i ↦ (u i).val) * B * diagonal (fun i ↦ (u i)⁻¹.val)
  have hCB : DiagSimilar C B := ⟨u, rfl⟩
  have hC : C ∈ cexA.pmFiber := mem_pmFiber_trans hCB.mem_pmFiber hB
  have hCij : ∀ i j, C i j = d i * B i j * (d j)⁻¹ := fun i j ↦ by
    simp [C, u]
  have hCA : C = cexA := eq_cexA_of_normalized hC
    (by rw [hCij]; simp [d]; field_simp) (by rw [hCij]; simp [d]; field_simp)
    (by rw [hCij]; simp [d]; field_simp) (by rw [hCij, h10]; simp)
    (by rw [hCij, h21]; simp) (by rw [hCij, h02]; simp)
  rw [hCA] at hCB
  exact hCB.symm

end Cex

open Cex in
/-- The fiber of `cexA` is a single diagonal-equivalence class. -/
theorem cexA_hasTrivialFiber : (cexA : Matrix (Fin 4) (Fin 4) 𝔽).HasTrivialFiber := by
  intro B hB
  -- Step 2: the `{0, 1, 2}` minor is the sum of the two `3`-cycle products.
  have h : B 0 1 * B 1 2 * B 2 0 + B 0 2 * B 2 1 * B 1 0 = 1 := by
    simpa [cexA] using minor_three hB (i := 0) (j := 1) (k := 2) (by decide)
  by_cases hcyc : B 0 1 * B 1 2 * B 2 0 = 0
  · -- Then the reverse cycle `0 → 2 → 1 → 0` is present in `B`, i.e. the forward one in `Bᵀ`.
    have hBt : Bᵀ ∈ cexA.pmFiber :=
      mem_pmFiber_trans (DiagEquivalent.mem_pmFiber (Or.inr (DiagSimilar.refl Bᵀ))) hB
    have hcyc' : Bᵀ 0 1 * Bᵀ 1 2 * Bᵀ 2 0 ≠ 0 := by
      simp only [transpose_apply]
      intro h0
      exact one_ne_zero (by linear_combination hcyc + h0 - h : (1 : 𝔽) = 0)
    exact Or.inr (by simpa using (diagSimilar_of_cycle hBt hcyc').transpose)
  · exact Or.inl (diagSimilar_of_cycle hB hcyc)

/-! ### Theorem 4.1 fails -/

/-- **Theorem 4.1 (`⇒`) is false** for `4 × 4` matrices over every field: `cexA ∈ 𝒟(4)`, but it
is not diagonally equivalent to a symmetric matrix and it has a cut. This does not use the
definition of irreducibility. -/
theorem not_theorem_4_1 :
    ¬ ∀ A : Matrix (Fin 4) (Fin 4) 𝔽,
      A.HasTrivialFiber → A.IsIrred ∧ (A.IsDiagEquivalentSymm ∨ ∀ X, ¬ A.HasCut X) :=
  fun h ↦ (h cexA cexA_hasTrivialFiber).2.elim cexA_not_isDiagEquivalentSymm (· _ cexA_hasCut)

/-- In particular Theorem 4.1 is false for `4 × 4` matrices over every field. -/
theorem not_hasTrivialFiber_iff :
    ¬ ∀ A : Matrix (Fin 4) (Fin 4) 𝔽,
      A.HasTrivialFiber ↔ A.IsIrred ∧ (A.IsDiagEquivalentSymm ∨ ∀ X, ¬ A.HasCut X) :=
  fun h ↦ not_theorem_4_1 fun A ↦ (h A).1

/-- The claim made in the proof of Theorem 4.1 (`⇒`) is false: the proof argues that an
irreducible matrix with a cut that is not diagonally equivalent to a symmetric matrix has a
nontrivial fiber, and `cexA` is such a matrix with a trivial fiber. -/
theorem not_theorem_4_1_proof_claim :
    ¬ ∀ A : Matrix (Fin 4) (Fin 4) 𝔽,
      A.IsIrred → (∃ X, A.HasCut X) → ¬ A.IsDiagEquivalentSymm → ¬ A.HasTrivialFiber :=
  fun h ↦ h cexA cexA_isIrred ⟨_, cexA_hasCut⟩ cexA_not_isDiagEquivalentSymm cexA_hasTrivialFiber

end Cex
