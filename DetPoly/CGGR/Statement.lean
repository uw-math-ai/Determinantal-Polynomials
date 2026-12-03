/-
Copyright (c) 2026 University of Washington Math AI Lab. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import Mathlib

/-!
# CGGR Theorem 1.1: the statement, for auditing

Chatterjee–Ghosh–Gurjar–Raj (CGGR), *Characterizing and testing principal minor equivalence of
matrices*, STOC 2025, Theorem 1.1:

> Let `A` and `B` be two `n × n` irreducible matrices over a field `𝔽`. Then, the corresponding
> principal minors of `A` and `B` are equal if and only if there exists a sequence of less than
> `2n` subsets `(X₁, X₂, …, X_k)` of `[n]` with the following property: there exists a sequence of
> `n × n` matrices `(A = A₀, A₁, …, A_k)` such that for all `i ∈ [k]`, `A_i ~DS ct(A_{i-1}, X_i)`,
> where `X_i` is `∅`, `[n]`, or a cut of `A_{i-1}`.

This file contains everything needed to check that the formal statement says this. It imports
only Mathlib and uses nothing from the rest of the project. The definitions are written from
Mathlib primitives (`Matrix.det`, `Matrix.rank`, `Matrix.submatrix`, `Matrix.diagonal`,
`Matrix.fromBlocks`, `Matrix.reindex`, `Finset`) and each cites the paper.

The proofs are in `DetPoly/CGGR/Main.lean`. To audit, read this file, then check there that

* `CGGR.theorem_1_1_of_loewy : LoewyTheorem.{u, max u v} → Theorem_1_1.{u, v}` depends only on the
  axioms `propext`, `Classical.choice` and `Quot.sound`, and
* `CGGR.theorem_1_1 : Theorem_1_1.{u, v}` depends in addition on `sorryAx`, through the unproved
  `Matrix.loewyNoCut_holds`.

Both facts are pinned by `#guard_msgs`, so the build fails if they change. `Main.lean` also proves
that each definition here agrees with the one the proof uses. Those proofs are kernel-checked
(most are `Iff.rfl`), so they do not need to be read.

## Differences from the paper's statement

1. **`n ≥ 1`** (`[Nonempty n]`). For `n = 0` the bound `k < 2n` cannot be met, while any two
   `0 × 0` matrices are irreducible and have the same principal minors.
2. **The chain ends at `B`.** The displayed statement never relates `A_k` to `B`. We take
   `A_k = B`, the reading under which the sequence turns `A` into `B`. The theorem under the
   weaker reading "`A_k` is diagonally equivalent to `B`" follows from this one: `A_k = B` is a
   special case, and conversely diagonal equivalence preserves principal minors.
3. **Any factorization.** The paper fixes the rank-one factorizations of the cross blocks (`q` is
   the first nonzero row of `A[X, X̄]`, `u` the first nonzero column of `A[X̄, X]`). Here a step may
   use any factorization. Since each step is only up to diagonal similarity, this changes nothing:
   for irreducible `A`, all factorizations give diagonally similar results (CGGR Remark 2.11,
   proved as `Matrix.cutTranspose_diagSimilar_cutTranspose`), and every matrix along a chain is
   irreducible.
4. **`ct(A, ∅)` and `ct(A, [n])`.** The paper defines `ct(A, X)` for cuts `X` of irreducible `A`
   only, but allows `X_i ∈ {∅, [n]}` in the theorem. `cutTranspose` below is the paper's block
   formula, defined for every `X`. At `∅` and `[n]` the factorization conditions are vacuous and
   the formula gives `Aᵀ` and `A`.
5. **Vectors on all of `[n]`.** The factors `p, v ∈ 𝔽^X` and `q, u ∈ 𝔽^X̄` are functions on all of
   `n`, of which only the relevant entries are used.
6. **Indexing.** Sets and steps are indexed from `0`: step `i < k` uses `X i` and goes from
   `M i` to `M (i + 1)`.

Not formalized: the "Furthermore" (polynomial-time algorithm) part of Theorem 1.1, and Loewy's
theorem (see `LoewyTheorem`). The theorem holds over every field, with no bound on its size.
-/

@[expose] public section

namespace CGGR

open scoped Matrix

variable {𝔽 n : Type*} [Field 𝔽] [Fintype n] [DecidableEq n]

/-- Principal minor equivalence (CGGR §2.1, `A ~PME B`): `det A[S] = det B[S]` for every
`S ⊆ [n]`, where `A[S]` is the principal submatrix with rows and columns in `S`. -/
def PrincipalMinorEquivalent (A B : Matrix n n 𝔽) : Prop :=
  ∀ S : Finset n, (A.submatrix ((↑) : S → n) ((↑) : S → n)).det =
    (B.submatrix ((↑) : S → n) ((↑) : S → n)).det

/-- Irreducibility (CGGR Definition 2.2): no simultaneous permutation `e` of the rows and columns
puts `A` in block upper triangular form `[[A₁, A₂], [0, A₃]]` with two nonempty diagonal blocks.
This is Mathlib's `Matrix.IsIndecomposable`, written out. -/
def IsIrreducible (A : Matrix n n 𝔽) : Prop :=
  ∀ (i j : ℕ) (A₁ : Matrix (Fin i) (Fin i) 𝔽) (A₂ : Matrix (Fin i) (Fin j) 𝔽)
    (A₃ : Matrix (Fin j) (Fin j) 𝔽) (e : Fin i ⊕ Fin j ≃ n),
    A = (Matrix.fromBlocks A₁ A₂ 0 A₃).reindex e e → i = 0 ∨ j = 0

/-- A cut (CGGR Definition 2.5): `2 ≤ |X| ≤ n - 2` (written `2 ≤ |X̄|`), and the cross blocks
`A[X, X̄]` and `A[X̄, X]` have rank at most one. -/
def IsCut (A : Matrix n n 𝔽) (X : Finset n) : Prop :=
  2 ≤ X.card ∧ 2 ≤ Xᶜ.card ∧
    (A.submatrix ((↑) : X → n) ((↑) : ↥Xᶜ → n)).rank ≤ 1 ∧
    (A.submatrix ((↑) : ↥Xᶜ → n) ((↑) : X → n)).rank ≤ 1

/-- Rank-one factorizations of the cross blocks of `X` (CGGR Definition 2.10):
`A[X, X̄] = p qᵀ` and `A[X̄, X] = u vᵀ`. -/
def IsCutFactorization (A : Matrix n n 𝔽) (X : Finset n) (p q u v : n → 𝔽) : Prop :=
  (∀ i ∈ X, ∀ j ∉ X, A i j = p i * q j) ∧ ∀ i ∈ X, ∀ j ∉ X, A j i = u j * v i

/-- The cut-transpose (CGGR Definition 2.10). If `A = [[A[X], p qᵀ], [u vᵀ, A[X̄]]]`, then
`ct(A, X) = [[A[X], p uᵀ], [q vᵀ, A[X̄]ᵀ]]`. -/
def cutTranspose (A : Matrix n n 𝔽) (X : Finset n) (p q u v : n → 𝔽) : Matrix n n 𝔽 :=
  fun i j ↦ if i ∈ X then (if j ∈ X then A i j else p i * u j)
    else (if j ∈ X then q i * v j else A j i)

/-- Diagonal similarity (CGGR §2.3, `A ~DS B`): `A = D B D⁻¹` for an invertible diagonal matrix
`D = diag(d)`. The paper writes `B = D A D⁻¹`; the relation is symmetric. -/
def DiagSimilar (A B : Matrix n n 𝔽) : Prop :=
  ∃ d : n → 𝔽ˣ,
    A = Matrix.diagonal (fun i ↦ (d i).val) * B * Matrix.diagonal (fun i ↦ (d i)⁻¹.val)

/-- Diagonal equivalence (CGGR §2.3): `A ~DS B` or `A ~DS Bᵀ`. -/
def DiagEquivalent (A B : Matrix n n 𝔽) : Prop :=
  DiagSimilar A B ∨ DiagSimilar A Bᵀ

/-- One step of the chain in Theorem 1.1: `X` is `∅`, `[n]` or a cut of `A`, and
`A' ~DS ct(A, X)` for some rank-one factorizations of the cross blocks of `X`. -/
def IsCutTransposeStep (A : Matrix n n 𝔽) (X : Finset n) (A' : Matrix n n 𝔽) : Prop :=
  (X = ∅ ∨ X = Finset.univ ∨ IsCut A X) ∧
    ∃ p q u v : n → 𝔽, IsCutFactorization A X p q u v ∧ DiagSimilar A' (cutTranspose A X p q u v)

/-- The right-hand side of Theorem 1.1, with `N = 2n`: there are `k < N`, sets `X 0, …, X (k-1)`
and matrices `A = M 0, M 1, …, M k = B` such that each `M (i + 1)` is obtained from `M i` by a
step at `X i`. -/
def CutTransposeChain (N : ℕ) (A B : Matrix n n 𝔽) : Prop :=
  ∃ (k : ℕ) (X : ℕ → Finset n) (M : ℕ → Matrix n n 𝔽), k < N ∧ M 0 = A ∧ M k = B ∧
    ∀ i < k, IsCutTransposeStep (M i) (X i) (M (i + 1))

/-- **CGGR Theorem 1.1.** For irreducible `n × n` matrices `A` and `B` over a field, with `n ≥ 1`,
the corresponding principal minors are equal iff fewer than `2n` cut-transpose steps lead from `A`
to `B`.

It quantifies over all fields in universe `v` and all index types in universe `u`. -/
def Theorem_1_1.{u, v} : Prop :=
  ∀ (𝔽 : Type v) [Field 𝔽] (n : Type u) [Fintype n] [DecidableEq n] [Nonempty n]
    (A B : Matrix n n 𝔽), IsIrreducible A → IsIrreducible B →
      (PrincipalMinorEquivalent A B ↔ CutTransposeChain (2 * Fintype.card n) A B)

/-- **Loewy (1986), Theorem 1** (CGGR Lemma 2.8(2)): an irreducible matrix of size at least `4`
with no cut is diagonally equivalent to every matrix with the same principal minors. CGGR cite it
without proof. It is not formalized; `CGGR.theorem_1_1_of_loewy` takes it as a hypothesis.

The proof applies it over the field of rational functions `𝔽(x_i : i ∈ n)`, which lives in
universe `max u v` when `𝔽 : Type v` and `n : Type u`. That is why `theorem_1_1_of_loewy` assumes
`LoewyTheorem.{u, max u v}`. -/
def LoewyTheorem.{u, v} : Prop :=
  ∀ (𝕂 : Type v) [Field 𝕂] (m : Type u) [Fintype m] [DecidableEq m] (A B : Matrix m m 𝕂),
    4 ≤ Fintype.card m → IsIrreducible A → (∀ X : Finset m, ¬ IsCut A X) →
      PrincipalMinorEquivalent A B → DiagEquivalent A B

end CGGR
