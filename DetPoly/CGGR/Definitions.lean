/-
Copyright (c) 2026 University of Washington Math AI Lab. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import DetPoly.CutTranspose

/-!
# Definitions for the CGGR principal-minor theorem

The objects in Theorem 1.1 of Chatterjee–Ghosh–Gurjar–Raj (CGGR), *Characterizing and testing
principal minor equivalence of matrices*, STOC 2025.

## Design

* A cut-transpose step makes no choice: `IsCutTransposeAt A X B` says `B = ct_X(A)` for *some*
  rank-one factorization of the cross blocks of `X`. For irreducible `A`, different
  factorizations give diagonally similar results (CGGR Remark 2.11), and CGGR Lemma 2.12 holds
  for every factorization.
* Chains record the cut sets, not the intermediate matrices (`CutSeq A Xs C`). The transfer
  lemmas (CGGR Lemma 2.15 for adjugates, Claim 3.8 for principal submatrices, and the descent
  from a field extension) move a cut sequence between different matrices: the sets stay the
  same, the matrices do not.
* `OffDiagNeZero` is the standing hypothesis of CGGR Section 3.
-/

@[expose] public section

namespace Matrix

variable {R 𝔽 n : Type*} [Fintype n] [DecidableEq n]

/-- Two matrices have the same corresponding principal minors. -/
def PrincipalMinorEquivalent [CommRing R] (A B : Matrix n n R) : Prop :=
  ∀ S : Finset n, (A.principalSubmatrix S).det = (B.principalSubmatrix S).det

/-- A rank-one factorization `A[X,Xᶜ] = p qᵀ`, `A[Xᶜ,X] = u vᵀ` of the cross blocks of `X`. -/
def IsCutFactorization [CommRing R] (A : Matrix n n R) (X : Finset n) (p q u v : n → R) : Prop :=
  (∀ i ∈ X, ∀ j ∉ X, A i j = p i * q j) ∧ ∀ i ∈ X, ∀ j ∉ X, A j i = u j * v i

/-- Every off-diagonal entry is nonzero: the standing assumption of CGGR Section 3. -/
def OffDiagNeZero [Zero R] (A : Matrix n n R) : Prop :=
  ∀ i j, i ≠ j → A i j ≠ 0

/-- `B` is the cut-transpose of `A` at the cut `X`, for some factorization of its cross blocks. -/
def IsCutTransposeAt [Field 𝔽] (A : Matrix n n 𝔽) (X : Finset n) (B : Matrix n n 𝔽) : Prop :=
  A.HasCut X ∧ ∃ p q u v : n → 𝔽, A.IsCutFactorization X p q u v ∧ B = A.cutTranspose X p q u v

/-- `CutSeq A Xs C`: cut-transposing `A` successively at the sets `Xs` can produce `C`. Each set
must be a cut of the matrix reached so far. -/
inductive CutSeq [Field 𝔽] : Matrix n n 𝔽 → List (Finset n) → Matrix n n 𝔽 → Prop
  | nil (A : Matrix n n 𝔽) : CutSeq A [] A
  | cons {A B C : Matrix n n 𝔽} {X : Finset n} {Xs : List (Finset n)} :
      A.IsCutTransposeAt X B → CutSeq B Xs C → CutSeq A (X :: Xs) C

/-- `A` and `B` are cut-transpose equivalent with respect to the cut sequence `Xs` (CGGR
Definition 2.14): the end of the chain is diagonally equivalent to `B`. -/
def CutTransposeEquivalentVia [Field 𝔽] (A : Matrix n n 𝔽) (Xs : List (Finset n))
    (B : Matrix n n 𝔽) : Prop :=
  ∃ C, CutSeq A Xs C ∧ DiagEquivalent C B

/-- Cut-transpose equivalence using fewer than `bound` cut-transposes (CGGR Theorem 1.1). -/
def CutTransposeEquivalentWithin [Field 𝔽] (bound : ℕ) (A B : Matrix n n 𝔽) : Prop :=
  ∃ Xs : List (Finset n), Xs.length < bound ∧ A.CutTransposeEquivalentVia Xs B

end Matrix
