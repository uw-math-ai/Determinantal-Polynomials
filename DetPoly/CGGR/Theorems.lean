/-
Copyright (c) 2026 University of Washington Math AI Lab. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import DetPoly.CGGR.Induction
public import DetPoly.CGGR.GenericDiagonal
public import DetPoly.CGGR.BaseCaseFour
public import DetPoly.Loewy.Main

/-!
# CGGR Theorem 1.1

* `cggr_theorem_1_1_of_hyps`: Theorem 1.1 assuming `LoewyNoCut` and `BaseCaseFour`, assembled
  from steps 1–4.
* `cggr_theorem_1_1_of_loewy`: Theorem 1.1 assuming only `LoewyNoCut`. `BaseCaseFour` is proved
  (`baseCaseFour_holds`, in `CGGR.BaseCaseFour`).
* `cggr_theorem_1_1`: the unconditional statement, from Loewy's theorem `loewyNoCut_holds`,
  proved in `DetPoly/Loewy/`.

CGGR Theorems 1.2 and 1.3 are polynomial-time claims and are not formalized; as existence
statements for a Boolean decider they would be trivial by classical choice. Their mathematical
content is CGGR Lemma 2.4 (reduction to irreducible blocks) and Section 5.1 (equality of two
`DET1` polynomials as principal minor equivalence of two block matrices, which needs
Cauchy–Binet).
-/

@[expose] public section

namespace Matrix

universe u v

/-- **CGGR Theorem 1.1**, assuming Loewy's theorem and the base case `n = 4`. For irreducible
matrices, equality of all corresponding principal minors is exactly cut-transpose equivalence
with fewer than `2 * card n` cut-transposes.

The paper implicitly assumes `n ≥ 1`: for empty `n` the bound `< 0` cannot be met, while any two
`0 × 0` matrices are irreducible and principal minor equivalent. -/
theorem cggr_theorem_1_1_of_hyps (hL : LoewyNoCut.{u, max u v}) (h4 : BaseCaseFour.{u, max u v})
    {𝔽 : Type v} [Field 𝔽] {n : Type u} [Fintype n] [DecidableEq n] [Nonempty n]
    {A B : Matrix n n 𝔽} (hA : A.IsIrred) (hB : B.IsIrred) :
    A.PrincipalMinorEquivalent B ↔ A.CutTransposeEquivalentWithin (2 * Fintype.card n) B := by
  refine ⟨fun h ↦ ?_, fun ⟨Xs, _, hXs⟩ ↦ hXs.principalMinorEquivalent⟩
  -- Over `𝔽(x)`, replace `A` and `B` by `(A + diag(x))^adj` and `(B + diag(x))^adj` (step 4).
  have h' := h.map (genericMap 𝔽 n)
  have hGA : A.genericCharmatrix.adjugate.OffDiagNeZero :=
    offDiagNeZero_adjugate_genericCharmatrix hA
  have hGB : B.genericCharmatrix.adjugate.OffDiagNeZero :=
    offDiagNeZero_adjugate_genericCharmatrix hB
  -- Their cut sequence (step 3) ...
  obtain ⟨Xs, hlen, hXs⟩ :=
    cggr_core hL h4 hGA hGB (h'.adjugate_add_diagonal (genericDiag 𝔽 n))
  -- ... is one for `A` and `B` over `𝔽(x)`, and hence over `𝔽` (step 4).
  refine CutTransposeEquivalentWithin.of_map (genericMap 𝔽 n) hA hB ⟨Xs, hlen, ?_⟩
  exact hXs.of_adjugate_add_diagonal ((isIrred_map_iff _).2 hA) ((isIrred_map_iff _).2 hB)
    (isUnit_det_genericCharmatrix A) (h'.add_diagonal _).det_eq

/-- **CGGR Theorem 1.1**, assuming only Loewy's theorem: CGGR Lemma 3.1 is proved
(`baseCaseFour_holds`). -/
theorem cggr_theorem_1_1_of_loewy (hL : LoewyNoCut.{u, max u v})
    {𝔽 : Type v} [Field 𝔽] {n : Type u} [Fintype n] [DecidableEq n] [Nonempty n]
    {A B : Matrix n n 𝔽} (hA : A.IsIrred) (hB : B.IsIrred) :
    A.PrincipalMinorEquivalent B ↔ A.CutTransposeEquivalentWithin (2 * Fintype.card n) B :=
  cggr_theorem_1_1_of_hyps hL baseCaseFour_holds hA hB

/-- Loewy (1986), Theorem 1, proved in `DetPoly/Loewy/` (`Matrix.Loewy.loewyNoCut`). -/
theorem loewyNoCut_holds : LoewyNoCut.{u, v} :=
  Loewy.loewyNoCut

/-- **CGGR Theorem 1.1.** For irreducible matrices, equality of all corresponding principal
minors is exactly cut-transpose equivalence with fewer than `2 * card n` cut-transposes. -/
theorem cggr_theorem_1_1 {𝔽 : Type v} [Field 𝔽] {n : Type u} [Fintype n] [DecidableEq n]
    [Nonempty n] {A B : Matrix n n 𝔽} (hA : A.IsIrred) (hB : B.IsIrred) :
    A.PrincipalMinorEquivalent B ↔ A.CutTransposeEquivalentWithin (2 * Fintype.card n) B :=
  cggr_theorem_1_1_of_loewy loewyNoCut_holds hA hB

end Matrix
