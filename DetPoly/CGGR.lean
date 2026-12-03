/-
Copyright (c) 2026 University of Washington Math AI Lab. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import DetPoly.CGGR.Definitions
public import DetPoly.CGGR.Hypotheses
public import DetPoly.CGGR.PrincipalMinors
public import DetPoly.CGGR.NonzeroEntries
public import DetPoly.CGGR.Invariance
public import DetPoly.CGGR.AdjugateCut
public import DetPoly.CGGR.Jacobi
public import DetPoly.CGGR.HartfielLoewy
public import DetPoly.CGGR.CutCalculus
public import DetPoly.CGGR.PairCut
public import DetPoly.CGGR.Induction
public import DetPoly.CGGR.BaseCaseFour
public import DetPoly.CGGR.GenericDiagonal
public import DetPoly.CGGR.Theorems
public import DetPoly.CGGR.Statement
public import DetPoly.CGGR.Main

/-!
# CGGR Theorem 1.1

A formalization of Theorem 1.1 of Chatterjee–Ghosh–Gurjar–Raj, *Characterizing and testing
principal minor equivalence of matrices* (STOC 2025).

**To audit the statement, read `CGGR.Statement`.** It imports only Mathlib, defines every notion
in the theorem, and states it as published as `CGGR.Theorem_1_1`. `CGGR.Main` proves it
(`CGGR.theorem_1_1_of_loewy`, and the `sorry`-dependent `CGGR.theorem_1_1`) and pins the axioms
with `#guard_msgs`. `lake comparator` checks `CGGR.theorem_1_1_of_loewy` against
`Audit/CGGRChallenge.lean`.

The top-level proof
`Matrix.cggr_theorem_1_1_of_hyps` is assembled from the lemmas below and uses no `sorry`; it
takes Loewy's theorem and CGGR Lemma 3.1 as hypotheses. By step:

1. `CGGR.PrincipalMinors`: basics of principal minor equivalence, the link to `detpoly`, and
   CGGR Lemma 2.12.
2. `CGGR.NonzeroEntries`: entrywise criteria for cuts and diagonal similarity, and CGGR
   Lemma 2.8 for `n ≤ 3`. `CGGR.Invariance`: how cut-transposes interact with diagonal
   similarity, irreducibility and diagonal shifts (CGGR Remark 2.11 and relatives).
3. `CGGR.Induction`: `Matrix.cggr_core`, the induction of CGGR Section 3. The paper's own
   contribution. Its ingredients: `CGGR.CutCalculus` (rank-one blocks, cuts of principal
   submatrices, CGGR Lemmas 3.2 and 3.4, minimal cuts) and `CGGR.PairCut` (CGGR Lemmas 3.5
   and 3.6).
4. `CGGR.GenericDiagonal`: the reduction to nonzero off-diagonal entries through
   `(diag(x) + A)^adj`, and descent from `𝔽(x)` back to `𝔽`. Its ingredients:
   `CGGR.AdjugateCut` (the adjugate of a cut-transpose is a cut-transpose of the adjugate, behind
   CGGR Lemma 2.13), `CGGR.Jacobi` (Jacobi's complementary minor identity, behind CGGR Lemma 2.1)
   and `CGGR.HartfielLoewy` (the generic adjugate of an irreducible matrix has no zero entries).

`CGGR.Hypotheses` names the two results CGGR use without proof in the conference version
(Loewy's theorem and the base case `n = 4`). The base case is proved in `CGGR.BaseCaseFour`
(`Matrix.baseCaseFour_holds`, using only Hartfiel–Loewy), so `Matrix.cggr_theorem_1_1_of_loewy`
assumes only Loewy's theorem, whose `sorry` is `Matrix.loewyNoCut_holds`.

`DetPoly/CGGR/README.md` has the status, proof hints for every `sorry`, the deliberate deviations
from the paper, and the working rules for this directory.
-/
