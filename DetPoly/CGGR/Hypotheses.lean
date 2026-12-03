/-
Copyright (c) 2026 University of Washington Math AI Lab. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import DetPoly.CGGR.Definitions

/-!
# Results CGGR use without proof

CGGR Theorem 1.1 rests on two statements whose proofs are not in the conference paper:

* `LoewyNoCut`: Loewy, *Principal minors and diagonal similarity of matrices*, Linear Algebra
  Appl. 78 (1986), 23–64, Theorem 1 (CGGR Lemma 2.8(2)). It is also the `⇐` direction of
  Al Ahmadieh's Theorem 4.1.
* `BaseCaseFour`: CGGR Lemma 3.1, the base case `n = 4` of the induction, proved in the appendix
  of the full version (arXiv:2410.01961). It is proved here, from Hartfiel–Loewy alone:
  `Matrix.baseCaseFour_holds` in `CGGR.BaseCaseFour`.

They are `Prop`s, not axioms. The main result takes them as hypotheses
(`Matrix.cggr_theorem_1_1_of_hyps`), so the CGGR-specific argument can be checked on its own;
`Matrix.cggr_theorem_1_1_of_loewy` discharges `BaseCaseFour`.

Both quantify over all fields in one universe and all index types in another. The reduction to
nonzero off-diagonal entries applies them over the generic field `𝔽(xᵢ : i ∈ n)`, which lives in
`Type (max u v)` when `𝔽 : Type v` and `n : Type u`.

The `n ≤ 3` half of CGGR Lemma 2.8 (Hartfiel–Loewy) is proved directly:
`Matrix.diagEquivalent_of_card_le_three`.
-/

@[expose] public section

namespace Matrix

/-- **Loewy (1986), Theorem 1.** An irreducible matrix of size at least 4 without cuts is
diagonally equivalent to every matrix with the same principal minors. -/
def LoewyNoCut.{u, v} : Prop :=
  ∀ (𝕂 : Type v) [Field 𝕂] (m : Type u) [Fintype m] [DecidableEq m] (A B : Matrix m m 𝕂),
    4 ≤ Fintype.card m → A.IsIrred → (∀ X : Finset m, ¬ A.HasCut X) →
      A.PrincipalMinorEquivalent B → DiagEquivalent A B

/-- **CGGR Lemma 3.1** (base case `n = 4`). If `A` is `4 × 4` with nonzero off-diagonal entries
and `B` has the same principal minors, then either `A` and `B` are diagonally equivalent, or they
have a common cut and cut-transposing `A` at any common cut gives a matrix diagonally equivalent
to `B`. -/
def BaseCaseFour.{u, v} : Prop :=
  ∀ (𝕂 : Type v) [Field 𝕂] (m : Type u) [Fintype m] [DecidableEq m] (A B : Matrix m m 𝕂),
    Fintype.card m = 4 → A.OffDiagNeZero → A.PrincipalMinorEquivalent B →
      DiagEquivalent A B ∨
        ((∃ X : Finset m, A.HasCut X ∧ B.HasCut X) ∧
          ∀ (X : Finset m) (p q r s : m → 𝕂), A.HasCut X → B.HasCut X →
            A.IsCutFactorization X p q r s → DiagEquivalent (A.cutTranspose X p q r s) B)

end Matrix
