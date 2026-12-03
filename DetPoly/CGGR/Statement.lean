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

> Let `A` and `B` be two `n × n` irreducible matrices over any field. Then, `A` and `B` are
> principal minor equivalent if and only if there exists a sequence of `n × n` matrices
> `(A = A₀, A₁, …, A_k)` with `k < 2n` such that
>
> for `0 ≤ i ≤ k - 1`, `A_{i+1} = ct(A_i, X_i)` for some cut `X_i` of `A_i`
>
> and `A_k` is diagonally equivalent to `B`.

This is `Theorem_1_1` below. This file contains everything needed to check that it says this. It
imports only Mathlib and uses nothing from the rest of the project. The definitions are written
from Mathlib primitives (`Matrix.det`, `Matrix.rank`, `Matrix.submatrix`, `Matrix.diagonal`,
`Matrix.fromBlocks`, `Matrix.reindex`, `Finset`) and each cites the paper.

## How the proof is checked

The proof is in `DetPoly/CGGR/Main.lean`. `lake comparator` (configured by `comparator.json`,
with the challenge `Audit/CGGRChallenge.lean`) checks that `CGGR.theorem_1_1 : Theorem_1_1.{u, v}`
proves exactly this statement, unconditionally (Loewy's theorem is proved in `DetPoly/Loewy/`),
uses only the axioms `propext`, `Classical.choice` and `Quot.sound`, and is accepted by Lean's
kernel. It checks the same for
`CGGR.theorem_1_1_of_loewy : LoewyTheorem.{u, max u v} → Theorem_1_1.{u, v}`, the CGGR-specific
argument with Loewy's theorem as a hypothesis. Nothing in `Main.lean` or `DetPoly/Loewy/` needs to
be read: what remains to audit is this file. `Main.lean` also pins the axioms of both with
`#guard_msgs`.

## Differences from the paper's statement

1. **`n ≥ 1`** (`[Nonempty n]`). For `n = 0` the bound `k < 2n` cannot be met, while any two
   `0 × 0` matrices are irreducible and have the same principal minors.
2. **Any finite linearly ordered index set.** The paper indexes rows and columns by
   `[n] = {1, …, n}`, and Definition 2.10 uses its order: `q` is the *first* nonzero row of
   `A[X, X̄]` and `u` the *first* nonzero column of `A[X̄, X]`. Here the indices are any finite
   type `n` with a linear order (`[LinearOrder n]`). For `Fin m` this is the paper's setting, and
   every finite linear order is isomorphic to some `Fin m`.
3. **`ct(A, X)` for every `X`.** The paper defines `ct(A, X)` only for cuts `X` of irreducible `A`.
   `cutTranspose` below is the paper's block formula, defined for every `X`. `Theorem_1_1` applies
   it only at cuts.
4. **Vectors on all of `[n]`.** The factors `p, v ∈ 𝔽^X` and `q, u ∈ 𝔽^X̄` are functions on all of
   `n`, of which only the relevant entries are used.

Not formalized: the polynomial-time algorithm (CGGR Theorem 1.2). Loewy's theorem (see
`LoewyTheorem`) is proved separately, in `DetPoly/Loewy/`. The theorem holds over every field,
with no bound on its size.
-/

@[expose] public section

namespace CGGR

open scoped Matrix

variable {𝔽 n : Type*} [Field 𝔽] [Fintype n]

section DecidableEq

variable [DecidableEq n]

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

/-- Diagonal similarity (CGGR §2.4, `A ~DS B`): `A = D B D⁻¹` for an invertible diagonal matrix
`D = diag(d)`. The paper writes `B = D A D⁻¹`; the relation is symmetric. -/
def DiagSimilar (A B : Matrix n n 𝔽) : Prop :=
  ∃ d : n → 𝔽ˣ,
    A = Matrix.diagonal (fun i ↦ (d i).val) * B * Matrix.diagonal (fun i ↦ (d i)⁻¹.val)

/-- Diagonal equivalence (CGGR §2.4): `A ~DS B` or `A ~DS Bᵀ`. -/
def DiagEquivalent (A B : Matrix n n 𝔽) : Prop :=
  DiagSimilar A B ∨ DiagSimilar A Bᵀ

end DecidableEq

section Order

/-! The rest of the file needs an order on the indices, which also decides equality. -/

variable [LinearOrder n]

/-- `q` is the first nonzero row of `A[X, X̄]` (CGGR Definition 2.10): on `X̄`, `q` is row `i₀`
of `A`, where `i₀` is the least element of `X` with `A[i₀, X̄] ≠ 0`. -/
def IsFirstNonzeroRow (A : Matrix n n 𝔽) (X : Finset n) (q : n → 𝔽) : Prop :=
  ∃ i₀ ∈ X, (∃ j ∉ X, A i₀ j ≠ 0) ∧ (∀ i ∈ X, i < i₀ → ∀ j ∉ X, A i j = 0) ∧
    ∀ j ∉ X, q j = A i₀ j

/-- `u` is the first nonzero column of `A[X̄, X]` (CGGR Definition 2.10): on `X̄`, `u` is column
`j₀` of `A`, where `j₀` is the least element of `X` with `A[X̄, j₀] ≠ 0`. -/
def IsFirstNonzeroCol (A : Matrix n n 𝔽) (X : Finset n) (u : n → 𝔽) : Prop :=
  ∃ j₀ ∈ X, (∃ i ∉ X, A i j₀ ≠ 0) ∧ (∀ j ∈ X, j < j₀ → ∀ i ∉ X, A i j = 0) ∧
    ∀ i ∉ X, u i = A i j₀

/-- One cut-transpose (CGGR Definition 2.10): `X` is a cut of `A`, `q` is the first nonzero row
of `A[X, X̄]`, `u` is the first nonzero column of `A[X̄, X]`, `p` and `v` are such that
`A[X, X̄] = p qᵀ` and `A[X̄, X] = u vᵀ`, and `A' = ct(A, X)`. -/
def IsCutTranspose (A : Matrix n n 𝔽) (X : Finset n) (A' : Matrix n n 𝔽) : Prop :=
  IsCut A X ∧ ∃ p q u v : n → 𝔽, IsFirstNonzeroRow A X q ∧ IsFirstNonzeroCol A X u ∧
    IsCutFactorization A X p q u v ∧ A' = cutTranspose A X p q u v

/-- The right-hand side of Theorem 1.1, with `N = 2n` (cut-transpose equivalence, CGGR
Definition 2.14, with fewer than `N` cut-transposes): there are `k < N`, sets `X 0, …, X (k-1)` and
matrices `A = M 0, M 1, …, M k` such that `M (i + 1) = ct(M i, X i)` for a cut `X i` of `M i`, and
`M k` is diagonally equivalent to `B`. -/
def CutTransposeEquivalent (N : ℕ) (A B : Matrix n n 𝔽) : Prop :=
  ∃ (k : ℕ) (X : ℕ → Finset n) (M : ℕ → Matrix n n 𝔽), k < N ∧ M 0 = A ∧
    (∀ i < k, IsCutTranspose (M i) (X i) (M (i + 1))) ∧ DiagEquivalent (M k) B

end Order

/-- **CGGR Theorem 1.1.** For irreducible `n × n` matrices `A` and `B` over a field, with `n ≥ 1`,
the corresponding principal minors are equal iff fewer than `2n` cut-transposes, each at a cut,
lead from `A` to a matrix diagonally equivalent to `B`.

It quantifies over all fields in universe `v` and all finite linearly ordered index types in
universe `u`. -/
def Theorem_1_1.{u, v} : Prop :=
  ∀ (𝔽 : Type v) [Field 𝔽] (n : Type u) [Fintype n] [LinearOrder n] [Nonempty n]
    (A B : Matrix n n 𝔽), IsIrreducible A → IsIrreducible B →
      (PrincipalMinorEquivalent A B ↔ CutTransposeEquivalent (2 * Fintype.card n) A B)

/-- **Loewy (1986), Theorem 1** (CGGR Lemma 2.8(2)): an irreducible matrix of size at least `4`
with no cut is diagonally equivalent to every matrix with the same principal minors. Loewy states
it over an arbitrary field. His hypothesis, that for every partition of `[n]` into `α` and `β` with
`|α|, |β| ≥ 2`, `rank A[α, β] ≥ 2` or `rank A[β, α] ≥ 2`, says that `A` has no cut. CGGR cite it
without proof. It is proved in `DetPoly/Loewy/` (`Matrix.Loewy.loewyNoCut`, transported by
`CGGR.loewyTheorem_iff`), which gives the unconditional `CGGR.theorem_1_1`.
`CGGR.theorem_1_1_of_loewy` takes it as a hypothesis, so that the CGGR-specific argument is also
checked on its own. It needs auditing only for that conditional statement.

The proof applies it over the field of rational functions `𝔽(x_i : i ∈ n)`, which lives in
universe `max u v` when `𝔽 : Type v` and `n : Type u`. That is why `theorem_1_1_of_loewy` assumes
`LoewyTheorem.{u, max u v}`. -/
def LoewyTheorem.{u, v} : Prop :=
  ∀ (𝕂 : Type v) [Field 𝕂] (m : Type u) [Fintype m] [DecidableEq m] (A B : Matrix m m 𝕂),
    4 ≤ Fintype.card m → IsIrreducible A → (∀ X : Finset m, ¬ IsCut A X) →
      PrincipalMinorEquivalent A B → DiagEquivalent A B

end CGGR
