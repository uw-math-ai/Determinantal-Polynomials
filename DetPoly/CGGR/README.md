# CGGR Theorem 1.1: handoff notes

Status as of 2026-11-22. Read all of this before changing anything under `DetPoly/CGGR/`, and
update it before you stop.

## Goal

Formalize Theorem 1.1 of Chatterjee–Ghosh–Gurjar–Raj, *Characterizing and testing principal minor
equivalence of matrices* (STOC 2025). Two irreducible `n × n` matrices over a field have the same
principal minors if and only if fewer than `2n` cut-transposes turn one into a matrix diagonally
equivalent to the other.

- The conference version is `CGGR.pdf` at the repository root. The proofs of Lemmas 2.6, 2.12,
  2.13, 2.15, 3.1 and Claim 4.1 are only in the full version, arXiv:2410.01961.
- Theorems 1.2 and 1.3 (polynomial-time algorithms) are out of scope. Do not reintroduce them as
  "there exists a Boolean decider" statements. Those are trivially true by classical choice, which
  is why they were removed.
- The repository's other project is Al Ahmadieh, *The fiber of the principal minor map*
  (`ahmadieh.tex` at the root). It shares infrastructure with this one: `Matrix.detpoly`,
  `Matrix.mvCharmatrix`, `DetPoly/Lemma-4-3.lean`, and the dependency on Loewy's theorem.

## Current state

`lake build` succeeds, and `DetPoly.lean` imports `DetPoly.CGGR`. `DetPoly/CGGR/` contains no
`sorry`: the former frontier `loewyNoCut_holds` in `Theorems.lean` is now
`Matrix.Loewy.loewyNoCut`, proved in `DetPoly/Loewy/` (2026-12-03; see its README). (14 at the
start of the first
2026-11-21 session; the third session proved Lemma 2.13, Jacobi and Hartfiel–Loewy; the
2026-11-22 session proved `cggr_core`, all of CGGR Section 3; a later 2026-11-22 session proved
`BaseCaseFour`, CGGR Lemma 3.1.)

**Theorem 1.1 is formalized unconditionally**: `#print axioms` of `Matrix.cggr_theorem_1_1` (and
of `CGGR.theorem_1_1` in `Main.lean`) shows only `propext`, `Classical.choice`, `Quot.sound`, with
`LoewyNoCut` supplied by `DetPoly/Loewy/`. The conditional versions are kept:
`cggr_theorem_1_1_of_loewy` (hypothesis `LoewyNoCut`, see below) and `cggr_theorem_1_1_of_hyps`
(both hypotheses).

**Audit entry point: `Statement.lean`.** It imports only Mathlib, restates every definition from
Mathlib primitives, and states Theorem 1.1 as published (`CGGR.Theorem_1_1`): fewer than `2n`
cut-transposes at cuts, then a diagonal equivalence with `B`. Its docstring lists the differences
from the paper's statement. (The LaTeX source also contains a commented-out draft of the theorem,
with steps at `∅` and `[n]` and each step up to diagonal similarity; that is not the published
statement.) `Main.lean` proves it from the proof's chains, proves that each restated definition
equals the project's (by `rfl`), and pins the axioms with `#guard_msgs`. The one restated
definition that differs is `IsCutTranspose`: like the paper, it uses the factorization with `q` the
first nonzero row of `A[X, X̄]` and `u` the first nonzero column of `A[X̄, X]`, so the statement
assumes `[LinearOrder n]`. The proof's chains may use any factorization. `Main.lean` redoes them
with the paper's (`exists_cutTransposes_of_cutSeq`, via `DiagSimilar.cutTranspose`). `lake comparator` (`comparator.json`, challenge
`Audit/CGGRChallenge.lean`) checks `CGGR.theorem_1_1` and `CGGR.theorem_1_1_of_loewy` against
`Statement.lean`. Keep
`Statement.lean` importing only Mathlib.

Measure progress with:

```
lake build DetPoly.CGGR 2>&1 | grep "declaration uses"   # 0 now; keep it there
```

| File | Contents | Sorries |
|---|---|---|
| `Definitions.lean` | `PrincipalMinorEquivalent`, `IsCutFactorization`, `OffDiagNeZero`, `IsCutTransposeAt`, `CutSeq`, `CutTransposeEquivalentVia`, `CutTransposeEquivalentWithin` | 0 |
| `Hypotheses.lean` | `LoewyNoCut`, `BaseCaseFour`: named `Prop`s, not axioms | 0 |
| `PrincipalMinors.lean` | Step 1: basics of principal minor equivalence (PME), PME ↔ `detpoly`, Lemma 2.12, the easy direction of 1.1 | 0 |
| `NonzeroEntries.lean` | Step 2: entrywise criteria for cuts and diagonal similarity, Lemma 2.8 (the `n ≤ 3` case is proved) | 0 |
| `Invariance.lean` | How `ct` interacts with diagonal similarity, irreducibility and diagonal shifts (Remark 2.11 and relatives) | 0 |
| `AdjugateCut.lean` | The exact identity `adj(ct_X(A)) = ct_X(adj A)` behind Lemma 2.13, over any commutative ring | 0 |
| `Jacobi.lean` | Jacobi's complementary minor identity, `Finset` version (ported from branch `anders-jacobi`) | 0 |
| `HartfielLoewy.lean` | Ingredients of Hartfiel–Loewy: coefficient lemma, shortest paths, Hessenberg corner minor | 0 |
| `CutCalculus.lean` | Step 3, generic: `RankOneOn`, `HasCutIn` (cuts of principal submatrices), Lemmas 3.2 and 3.4, `IsMinimalCut`, cycles of cut-transposes | 0 |
| `PairCut.lean` | Step 3: Lemma 3.5 (relative to `A[U]`), the four-vertex step via `BaseCaseFour`, Lemma 3.6 | 0 |
| `Induction.lean` | Step 3: `cggr_core` (all of CGGR §3): Claim 3.8, Lemma 3.9 (and its gluing step `diagEquivalent_or_cutTranspose_of_diagEquivalent`), the induction; also the older `collapseCompl` gluing lemmas | 0 |
| `BaseCaseFour.lean` | CGGR Lemma 3.1 (`baseCaseFour_holds`), from Hartfiel–Loewy only; `4 × 4` determinants, cycle sums | 0 |
| `GenericDiagonal.lean` | Step 4: reduction to nonzero off-diagonal entries via `(diag(x) + A)^adj` over `𝔽(x)`, and descent back to `𝔽` | 0 |
| `Theorems.lean` | `cggr_theorem_1_1_of_hyps`, `cggr_theorem_1_1_of_loewy` and `cggr_theorem_1_1`; `loewyNoCut_holds` from `DetPoly/Loewy/` | 0 |
| `Statement.lean` | The audit file: Mathlib-only restatement of every definition, of Theorem 1.1 as published (`CGGR.Theorem_1_1`), and of `CGGR.LoewyTheorem` | 0 |
| `Main.lean` | Proves `CGGR.Theorem_1_1` from `cggr_theorem_1_1_of_loewy`; definition bridges; `#guard_msgs` on the axioms | 0 |

Proved along the way (checked with `#print axioms`: only `propext`, `Classical.choice`,
`Quot.sound`):
- all of step 1 (`PrincipalMinors.lean`), including Lemma 2.12
  (`principalMinorEquivalent_cutTranspose`) and `principalMinorEquivalent_iff_detpoly_eq`;
- the easy direction of Theorem 1.1, `CutTransposeEquivalentVia.principalMinorEquivalent`;
- `hasCut_iff_cross` and `OffDiagNeZero.diagSimilar_iff`;
- the gluing lemmas `diagSimilar_of_collapseCompl` and `diagSimilar_cutTranspose_of_collapseCompl`;
- `collapseCompl_cutTranspose_self` and `collapseCompl_cutTranspose_compl`;
- `isCutFactorization_cutTranspose`, `isIrred_map_iff` and `OffDiagNeZero.isIrred`;
- `genericCharmatrix_eq` and `adjugate_genericCharmatrix` (the link to `mvCharmatrix`);
- `detpoly_ne_zero` and `isUnit_det_genericCharmatrix`;
- `diagEquivalent_of_card_le_three` (Lemma 2.8 for `n ≤ 3`, Hartfiel–Loewy), so
  `diagEquivalent_of_forall_not_hasCut` now depends only on the hypothesis `LoewyNoCut`;
- the nullity theorem `rank_finsetSubmatrix_inv` and Lemma 2.6 `hasCut_adjugate_add_diagonal_iff`;
- `hasCut_map_iff`, `DiagSimilar.of_map`, `DiagEquivalent.of_map`, `CutTransposeEquivalentVia.of_map`
  and `CutTransposeEquivalentWithin.of_map`: the whole descent from `𝔽(x)` to `𝔽`;
- everything in `Invariance.lean` (see "New lemmas" below);
- Jacobi `det_adjugate_principalSubmatrix` and Lemma 2.1 `PrincipalMinorEquivalent.adjugate_add_diagonal`;
- Lemma 2.13 `adjugate_cutTranspose_diagSimilar` and hence Lemma 2.15
  `CutTransposeEquivalentVia.of_adjugate_add_diagonal`;
- Hartfiel–Loewy `offDiagNeZero_adjugate_genericCharmatrix`.

- **all of step 3** (2026-11-22): `cggr_core`, with Lemmas 3.2, 3.3 (singleton case), 3.4, 3.5,
  3.6, Claim 3.8 and Lemma 3.9. See "New lemmas from the 2026-11-22 session" below.
- **CGGR Lemma 3.1** (later 2026-11-22 session): `baseCaseFour_holds`. See "New lemmas from the
  `BaseCaseFour` session" below.

So steps 1–4 and the base case are proved, and with Loewy's theorem from `DetPoly/Loewy/` so is
the unconditional `cggr_theorem_1_1` (`#print axioms Matrix.cggr_theorem_1_1`:
`[propext, Classical.choice, Quot.sound]`).

New lemmas available from step 1 and 2 (all proved):
- `det_add_diagonal_eq_sum`: `det (M + diagonal d) = ∑_T det M[T] ∏_{i ∉ T} dᵢ`;
  `detpoly_eq_sum` and `coeff_detpoly_compl` (the coefficient of `∏_{i ∉ S} xᵢ` in `f_A` is
  `det A[S]`) follow from it.
- `det_principalSubmatrix_principalSubmatrix` and `PrincipalMinorEquivalent.principalSubmatrix`:
  a principal minor of `A[S]` is a principal minor of `A`, so PME restricts.
- `principalSubmatrix_cutTranspose` (Observation 3.7, a literal equality, with cut
  `X.subtype (· ∈ S)` and factors `p ∘ (↑)` etc.) and `IsCutFactorization.principalSubmatrix`.
- `cutTranspose_map` and `IsCutFactorization.map`: both commute with ring homomorphisms.
- `det_cutTranspose`: `det ct_X(A) = det A` over any commutative ring, for every factorization.
- `rank_le_one_iff_mul_eq_mul`: a matrix has rank `≤ 1` iff its `2 × 2` minors vanish.

New lemmas from the 2026-11-21 session (all proved):
- **Small index types** (`NonzeroEntries.lean`): `eq_or_eq_or_eq_of_card_le_three`,
  `IsIrred.ne_zero_or_of_card_le_three` (every vertex reaches every other in at most two steps),
  `det_principalSubmatrix_singleton`, `det_principalSubmatrix_pair`, `det_eq_of_card_eq_three`
  (explicit `1 × 1`, `2 × 2`, `3 × 3` determinants on any index type), and `diagSimilar_of_cycles`
  (for `n ≤ 3`, equal diagonals, 2-cycle products and oriented 3-cycle products give `DiagSimilar`,
  zeros allowed).
- **Invariance** (`Invariance.lean`):
  - `DiagSimilar.hasCut_iff`, `DiagSimilar.isIrred_iff`;
  - `DiagSimilar.cutTranspose`: `A' ~DS A`, `A` irreducible ⇒ `ct_X(A', f') ~DS ct_X(A, f)` for any
    factorizations `f'`, `f`. Remark 2.11 is the case `A' = A`
    (`cutTranspose_diagSimilar_cutTranspose`). Only nonzero cross blocks are really needed;
  - `exists_scale_of_mul_eq`: two factorizations of a nonzero rank-one block differ by a scalar;
  - `IsIrred.cutTranspose`, `IsCutTransposeAt.isIrred`, `CutSeq.isIrred`: irreducibility survives
    cut-transposes. This replaces the planned "PME preserves irreducibility" helper;
  - `cutTranspose_add_diagonal` and `isCutFactorization_add_diagonal_iff`;
  - `HasCut.nonempty`, `HasCut.compl_nonempty`, `HasCut.exists_isCutFactorization`.
- **Adjugates and inverses** (`GenericDiagonal.lean`): `finsetSubmatrix_mul` (block splitting of a
  product), `rank_le_rank_of_mulVec`, `adjugate_eq_det_smul_inv`, `rank_finsetSubmatrix_adjugate`,
  `rank_eq_zero_iff`, `isIrred_add_diagonal_iff`, `hasCut_add_diagonal_iff`, `IsIrred.adjugate`
  (via the nullity theorem), `DiagSimilar.inv`, `DiagSimilar.of_smul`, `DiagSimilar.of_adjugate`,
  `DiagEquivalent.of_adjugate`, `DiagEquivalent.of_add_diagonal`.
- **Chain transfer**: `CutSeq.of_map` (descent) and `CutSeq.of_adjugate_add_diagonal` (Lemma 2.15).
  Both re-choose factorizations over the target and compare step by step with
  `DiagSimilar.cutTranspose`; the intermediate matrices stay irreducible by `IsIrred.cutTranspose`.

New lemmas from the third 2026-11-21 session (`AdjugateCut.lean`, all proved, over any
commutative ring, no invertibility):
- `det_fromBlocks_vecMulVec`: `det [[M, p qᵀ], [C, N]] = det M det N − (qᵀ adj N) C (adj M p)`.
  Only the top right block needs rank one; `C` is arbitrary. `det_eq_of_cross_eq_mul` is the
  same on `n` for a set `X` with `A[X, Xᶜ] = p qᵀ` (blocks indexed by `↥X` and
  `{j // j ∉ X}`, as in `det_cutTranspose_of_isUnit`).
- `adjugate_apply_of_cross_eq_mul`: `A[X, Xᶜ] = p qᵀ` ⇒ `adj(A) i j = −(adj(A[X]) p)ᵢ (qᵀ adj(A[Xᶜ]))ⱼ`
  for `i ∈ X`, `j ∉ X`. The primed version is the other cross block (via `Aᵀ`).
- `adjugate_cutTranspose_apply_of_mem` / `_of_notMem`: the diagonal blocks of `adj(ct_X(A))` are
  `adj(A)[X]` and `adj(A)[Xᶜ]ᵀ`, for every factorization.
- `IsCutFactorization.compl`: `(X, p, q, u, v)` ↦ `(Xᶜ, u, v, p, q)`.
- `exists_adjugate_cutTranspose`: `adj(A)` has a factorization `P, Q, U, V` at `X` with
  `adj(ct_X(A, p, q, u, v)) = ct_X(adj A, P, Q, U, V)` (the factors are
  `P = adj(M) p`, `Q = −adj(N)ᵀ q`, `U = −adj(N) u`, `V = adj(M)ᵀ v`).

Also from the third session:
- **Jacobi** (`Jacobi.lean`): `det_mul_det_adjugate_principalSubmatrix` (multiplied through by
  `det M`, true for every `S`) and `det_adjugate_principalSubmatrix` (nonempty `S`). This is a
  port of `Matrix.det_principalSubmatrix_adjugate` from `DetPoly/DesnanotJacobi.lean` on branch
  `anders-jacobi`, restated for `Finset` (that branch makes `principalSubmatrix` take a `Set`).
  The names differ from the branch's on purpose, so a later merge does not clash. If the branch is
  merged, this file can become a corollary of the `Set` version.
- **Hartfiel–Loewy** (`HartfielLoewy.lean`):
  - `coeff_adjugate_mvCharmatrix`: for `i, j ∈ S`, the coefficient of `∏_{k ∉ S} xₖ` in
    `adj(diag(x) + A)ᵢⱼ` is `adj(A[S])ᵢⱼ`, over any commutative ring. It is proved like
    `coeff_detpoly_compl`: replacing row `j` by `eᵢ` gives `A' + diag(x with xⱼ = 0)`.
  - `adjugate_apply_zero_last_of_hessenberg`: if `B : Matrix (Fin (m+1))` vanishes above the
    superdiagonal, then `adj(B)₀ₘ = (−1)^m ∏ B s (s+1)`. Proof: Laplace along the last row
    (`det_succ_row`), then `det_of_isLowerTriangular`.
  - `IsIrred.exists_shortest_path`: `f : ℕ → n` with `f 0 = i`, `f m = j`, edges along the path,
    no forward shortcuts, injective on `[0, m]`. Works over any `[Zero R]`, for `[Finite n]`.
  - `IsIrred.exists_adjugate_principalSubmatrix_ne_zero`: over a domain, `adj(A[V])ᵢⱼ ≠ 0` for
    `V` the vertex set of a shortest path. This gives every entry, diagonal ones included.

New lemmas from the 2026-11-22 session (CGGR Section 3, all proved, `#print axioms` clean):
- **Rank-one blocks** (`CutCalculus.lean`): `RankOneOn M X Y` (the `2 × 2` minors of `M[X, Y]`
  vanish). `rankOneOn_of_pivot` needs only the minors through one fixed nonzero entry; most cut
  proofs in §3 are one application of it. `RankOneOn.union` glues two blocks sharing a column.
  `rankOneOn_transpose`: `Mᵀ.RankOneOn X Y ↔ M.RankOneOn Y X`.
- **Cuts of principal submatrices**: `HasCutIn A U X` says that `X` is a cut of `A[U]`, stated
  on `n` (no subtypes). `hasCut_principalSubmatrix_iff` and `hasCutIn_iff_hasCut_principalSubmatrix`
  translate to `HasCut` on `↥U`; `hasCut_iff_hasCutIn` (`U = univ`) and `hasCut_iff_rankOneOn`
  relate it to `HasCut`. `HasCutIn.compl`, `HasCutIn.restrict` (restriction to `V ⊆ U` if both
  sides keep two elements), `hasCutIn_of_pivot`, `hasCut_transpose_iff`,
  `DiagEquivalent.hasCut_iff`, `IsCutFactorization.hasCut`.
- **Cut-transposes**: `cutTranspose_transpose` (`Aᵀ.ct X v u q p = (A.ct X p q u v)ᵀ`),
  `IsCutFactorization.transpose`, `IsCutFactorization.cutTranspose_cutTranspose` (the involution,
  with the factors `p u q v` of `ct_X(A)`), `OffDiagNeZero.cutTranspose`, `OffDiagNeZero.transpose`,
  `OffDiagNeZero.principalSubmatrix`, `DiagEquivalent.cutTranspose`.
  `isCutFactorization_cutTranspose` moved here from `Induction.lean`.
- **PME consequences**: `OffDiagNeZero.of_principalMinorEquivalent` (nonzero off-diagonal entries
  pass from `A` to `B` through the 2-cycles), `PrincipalMinorEquivalent.diag_eq`, `.mul_eq`
  (2-cycles), `.transpose_right`.
- **Lemma 3.2**: `HasCut.cutTranspose_of_nested` (a cut inside `X` or `Xᶜ` stays a cut of
  `ct_X(A)`) and `HasCut.cutTranspose_symmDiff` (a cut `T` crossing `X` gives the cut `T ∆ X` of
  `ct_X(A)`). Only the factorization at `X` and the bottom-left block of `T` are used.
- **Lemma 3.4 and minimal cuts**: `hasCut_of_hasCutIn_insert`; `IsMinimalCut` (inclusion-minimal),
  `exists_isMinimalCut` (take one of minimal size), `IsMinimalCut.not_hasCutIn_insert` (Lemma 3.3,
  singleton case: `A[S + u]` has no cut), `IsMinimalCut.cutTranspose` (minimality survives a
  cut-transpose at a set nested with `S`).
- **Cycles**: `DiagSimilar.cycle_eq`, `DiagEquivalent.cycle_eq` (a `~DE` of principal submatrices
  fixes all 3-cycle products through a vertex, up to reversing all of them),
  `cycle_cutTranspose_left`/`_right` (the 3-cycles of `ct_S(A)` through `s ∈ S` are those of `A`
  inside `S + t` and those of `Aᵀ` inside `S̄ + s`).
- **Lemma 3.5** (`PairCut.lean`): `triangle_straight_or_flipped` (Hartfiel–Loewy on `{a, b, t}`
  as a statement about the ratio `B t a / B t b`), `ratio_eq_of_straight`, `ratio_eq_of_flipped`,
  `straight_of_ratio_eq`, `ratio_eq_of_ratio_eq`; `cross_of_baseCaseFour` (the four-vertex step:
  `BaseCaseFour` plus Lemma 3.2(2) on `A[{a, b, s, t}]`); `hasCutIn_insert_of_cross`;
  `HasCutIn.pairCut` (Lemma 3.5 inside `A[U]`).
- **Lemma 3.6**: `IsMinimalCut.hasCut_of_three_le`; the Loewy wrapper
  `diagEquivalent_principalSubmatrix_of_not_hasCutIn` and `not_hasCutIn_of_diagEquivalent`;
  `IsMinimalCut.exists_hasCut_cutTranspose` (Lemmas 3.5 + 3.6: `S` is a cut of `B` or of
  `ct_X(B)`).
- **Lemma 3.9 and Claim 3.8** (`Induction.lean`): `diagSimilar_of_cycles_glue` (two matrices with a
  common cut `S` whose 3-cycles through `s` agree inside `S + t` and inside `S̄ + s` are `~DS`),
  `diagEquivalent_or_cutTranspose_of_principalSubmatrix` (Lemma 3.9), `liftCut`,
  `liftCut_subtype`, `liftCut_nested`, `hasCut_liftCut`, `CutSeq.lift` (Claim 3.8),
  `CutSeq.append_single`, `cggr_core_step`, `cggr_core`.

New lemmas from the `BaseCaseFour` session (`BaseCaseFour.lean`, all proved, `#print axioms`
clean):
- **Gluing step of Lemma 3.9** (`Induction.lean`): `diagEquivalent_or_cutTranspose_of_diagEquivalent`
  takes `A[S + t] ~DE B[S + t]` and `A[S̄ + s] ~DE B[S̄ + s]` as hypotheses for any common cut
  `S`. Lemma 3.9 (`diagEquivalent_or_cutTranspose_of_principalSubmatrix`) is now a three-line
  corollary; its statement is unchanged.
- **Small determinants**: `det_fin_four` (grouped by cycle type), `det_eq_of_card_eq_four` (any
  index type with four elements), `det_principalSubmatrix_triple`.
- **Cycle sums**: `PrincipalMinorEquivalent.cycle_add_eq` (a `3 × 3` minor fixes the sum of the
  two oriented 3-cycles), `.fourCycle_eq` (for `n = 4`, the sum of the six oriented 4-cycles),
  `.cycle_eq_of_degenerate`.
- **Triangles**: `triangle_cycles` (Hartfiel–Loewy on `{o, i, j}` as "straight or flipped" cycle
  equations, no distinctness needed), `diagSimilar_of_triangles` (three triangles through `o`
  agree ⇒ `~DS`).
- **Normalization**: `exists_diagSimilar_row_eq` (rescale `B` so that row `o` equals that of `A`),
  `DiagEquivalent.of_transpose_right`, `hasCut_pair_of_mul_eq` (a cut `{o, x} | {y, z}` from two
  minors through a pivot).
- **The core**: `core_flip_of_row_eq` / `core_flip` (one flipped triangle ⇒ `~DE` or the common cut
  `{o, x}`), `exists_hasCut_of_not_diagEquivalent`, `diagEquivalent_or_cutTranspose_of_card_eq_four`,
  `baseCaseFour_of_card_eq_four`, `baseCaseFour_holds`.

## How the top-level proof goes

Given irreducible `A` and `B` over `𝔽` with the same principal minors:

1. **Pass to the generic field.** Over `𝔽(x) = Frac 𝔽[xᵢ : i ∈ n]`, set `G_A = (A + diag(x))^adj`
   (`A.genericCharmatrix.adjugate`).
2. **Make the entries nonzero.** By Hartfiel–Loewy, `G_A` and `G_B` have nonzero off-diagonal
   entries. By Lemma 2.1 (`⇒`), they have the same principal minors.
3. **Find the cut sequence.** `cggr_core` gives a cut sequence `Xs` with `length < 2n` from `G_A`
   to `G_B`.
4. **Move back to `A` and `B`.** Lemma 2.15 (`⇐`) makes the same `Xs` a cut sequence from
   `A.map f` to `B.map f`.
5. **Descend to `𝔽`.** `CutTransposeEquivalentWithin.of_map` brings the sequence down to `𝔽`.

## The two named hypotheses (both proved)

- `LoewyNoCut`: Loewy, *Principal minors and diagonal similarity of matrices*, Linear Algebra
  Appl. 78 (1986), 23–64, Theorem 1. For `n ≥ 4`, an irreducible matrix with no cut is
  diagonally equivalent to every matrix with the same principal minors. It is a 42-page paper.
  **Proved** in `DetPoly/Loewy/` (`Matrix.Loewy.loewyNoCut`), used as `loewyNoCut_holds`.
- `BaseCaseFour`: CGGR Lemma 3.1, the `n = 4` base case. **Proved** (`baseCaseFour_holds`, in
  `BaseCaseFour.lean`), from Hartfiel–Loewy only, without the full version's appendix. **How it
  is used**: as in the paper, only inside Lemma 3.5, on four-element principal submatrices
  `A[{a, b, s, t}]` (`cross_of_baseCaseFour`), and both of its clauses are needed there (the
  common cut, and `ct(A, X) ~DE B` for that cut). The main induction needs no separate `n = 4`
  base case. For `A` without a cut, `BaseCaseFour` contains Loewy's theorem for `n = 4` with
  nonzero off-diagonal entries, so that special case of Loewy is now proved too
  (`exists_hasCut_of_not_diagEquivalent`). `LoewyNoCut` for `n = 4` still allows zero entries.
  **The proof**: relative to a vertex `o`, each triangle `{o, i, j}` is straight or flipped
  (Hartfiel–Loewy). With `t i j = A i j / (A i o A o j)`, flipping only `{o, y, z}` is
  compatible with the triangle `{x, y, z}` and with `det` only if `t y z = t z y` (nothing
  flipped), or `{t x y, t z x} = {t x z, t y x}`, which is the cut `{o, x}` or `A ~DS Bᵀ`. The
  "every common cut" clause is the gluing step of Lemma 3.9 with Hartfiel–Loewy on both
  3-element sides.
- **Universes.** `LoewyNoCut.{u, v}` quantifies over fields in `Type v` and index types in
  `Type u`. The top theorem takes `LoewyNoCut.{u, max u v}`, because the generic field
  `FractionRing (MvPolynomial n 𝔽)` lives in `Type (max u v)`.

## Deliberate deviations from the paper (do not "fix" them back)

1. **`[Nonempty n]` in Theorem 1.1.** Without it the statement is false: for empty `n`, the bound
   `< 0` cannot be met.
2. **The `⇐` directions of Lemmas 2.1, 2.9 and 2.15 need `det (A + D) = det (B + D)`.** As stated in
   the conference version they are false. For `3 × 3` matrices, `adj(-M) = adj(M)`. So `A = J - I`,
   `D = 2I` and `B = -A - 2D` give `(A + D)^adj = (B + D)^adj`, while `A` and `B` have different
   diagonals. The paper only uses these lemmas when `A` and `B` have the same principal minors,
   which implies equal determinants, so its argument is fine. `CutTransposeEquivalentVia.of_adjugate_add_diagonal`
   carries the determinant hypothesis. Lemma 2.1 is stated only in the `⇒` direction, which needs
   no invertibility.
3. **Lemma 2.12 is stated for every factorization and without irreducibility.** This is stronger
   than the paper's version, and it is true.
4. **Lemma 2.13 is stated for invertible `A` only.** That is the only case used. (The paper states
   it without invertibility. The exact identity `exists_adjugate_cutTranspose` holds for every `A`
   over any commutative ring; only the irreducibility of `adj A`, needed for Remark 2.11, uses
   invertibility.)
5. **Generic diagonal instead of Claim 4.1.** Claim 4.1 needs `|𝔽| > 10 n⁵` and, for small fields,
   a field extension (Remark 4.2) whose descent back to `𝔽` the paper never spells out. The
   generic diagonal needs no field-size bound, but the descent lemmas in step 4 are still required.
6. **Lemma 2.8 is split in two.** The case `n ≤ 3` is proved (`diagEquivalent_of_card_le_three`);
   the case `n ≥ 4` is `LoewyNoCut`.
7. **Lemma 2.15 does not use irreducibility of `B`.** The hypothesis is kept (as `_hB`, to silence
   the unused-variable linter) so the statement matches the paper; it can be dropped later.
8. **Lemma 3.9 concludes `~DE`, not `~DS`.** The conference version says "`A ~DS B` or
   `ct(A, S) ~DS B`". Its hypotheses fix `A[S̄ + s] ~DS B[S̄ + s]`; in its Case II
   (`A[S + t] ~DS B[S + t]ᵀ`) the argument gives `ct(A, S) ~DS Bᵀ`, since `ct(A, S)` keeps the
   `S`-side and transposes the `S̄`-side. The induction only needs `~DE`, which is what
   `diagEquivalent_or_cutTranspose_of_principalSubmatrix` states.
9. **`cggr_core` does not use `hB : B.OffDiagNeZero`.** It follows from `hA` and principal minor
   equivalence (`OffDiagNeZero.of_principalMinorEquivalent`). The binder is `_hB`, so that the
   statement and its use in `Theorems.lean` are unchanged.
10. **Minimal cuts and Lemmas 3.2–3.5 are stated in the forms the proof uses.** `IsMinimalCut` is
    inclusion-minimality, as in the paper, and is chosen of minimal size. Lemma 3.3 is only needed
    (and only proved) for `T = {t}`. Lemma 3.2 is proved in the directions used: nested cuts
    survive, and crossing cuts `T` give `T ∆ X`. Lemma 3.5 is stated for a principal submatrix
    `A[U]` (`HasCutIn`), because Lemma 3.6 applies it to `A[S + {s, t}]`; its conclusion gives
    both cuts `P + a` and `P + b` (the paper's `X₁`, `X₂`).

## Design decisions (keep them)

- **Factors are explicit.** `cutTranspose A X p q u v` takes the rank-one factors as arguments.
  `IsCutTransposeAt` only says that some factorization exists. (Only the audited statement fixes
  the paper's factorization; `Main.lean` converts.) Following the convention from
  `DetPoly/CutTranspose.lean`, factors are total functions `n → 𝔽`, and the hypotheses about them
  are guarded by `i ∈ X`.
- **Chains record cut sets, not matrices.** `CutSeq A Xs C` does this, and chain endpoints are
  compared only up to `DiagEquivalent`. The transfer lemmas (2.15, Claim 3.8, descent) move a
  sequence between different matrices: the sets are what stay fixed.
- **Section 3 works with nonzero off-diagonal entries.** There, cuts and diagonal similarity are
  equations between entries (`hasCut_iff_cross`, `OffDiagNeZero.diagSimilar_iff`), so most of §3
  should reduce to `field_simp` and `ring`.
- **General index types.** Index types are any `Fintype n`, with `Finset n` subsets. The §3
  induction recurses into principal submatrices `Matrix ↥S ↥S`, so do not switch to `Fin n`.

## Sorry inventory, with hints

Steps 1 and 2 (`PrincipalMinors.lean`, `NonzeroEntries.lean`) and `Invariance.lean`: done.

Step 3 (`CutCalculus.lean`, `PairCut.lean`, `Induction.lean`): **done** (2026-11-22).
- `cggr_core`: strong induction on `card n` (`cggr_core_step`). How the old hints played out:
  - **Entrywise throughout.** With nonzero off-diagonal entries, every §3 statement became an
    identity between entries. Cuts are `RankOneOn` blocks proved through one pivot entry, and
    diagonal similarity is checked on 3-cycles through one vertex (`OffDiagNeZero.diagSimilar_iff`).
    Each algebraic step is `apply mul_left_cancel₀ (nonzero)` followed by `linear_combination`.
  - **Bound.** The induction hypothesis is the strict bound `< 2m`; `A[S̄ + s]` has size
    `n − |S| + 1`, and steps 2 and 4 of `cggr_core_step` add at most two sets: `< 2n`.
  - **Lemma 3.9** was not done with `collapseCompl` after all: gluing 3-cycles
    (`diagSimilar_of_cycles_glue`) avoids normalizing the factorizations of `B`. The
    `collapseCompl` gluing lemmas stay in `Induction.lean` but are unused.
  - **Claim 3.8** follows the chain-transfer pattern of `CutSeq.of_map`, with Observation 3.7 being
    the literal equality `principalSubmatrix_cutTranspose` and `liftCut_subtype`.
  - **Base cases.** Only "no cut" (Lemma 2.8). `n = 4` is not special in the induction.

Former frontier (`Theorems.lean`):
- `loewyNoCut_holds`: Loewy (1986). **Done**, in `DetPoly/Loewy/`.

Base case (`BaseCaseFour.lean`): **done**. How the old hints played out:
- The "every common cut" clause did not need `HasCut.cutTranspose_symmDiff`: for `n = 4` both
  sides of a cut have two elements, so Lemma 3.9's gluing step applies directly once Hartfiel–Loewy
  gives `~DE` on the two 3-element sides.
- The existence of a common cut used neither `triangle_straight_or_flipped` nor the ratio
  lemmas. Instead: rescale `B` so that row `o` agrees with `A`, after which "straight" means
  `B i j = A i j`; the determinant enters only through the sum of the six 4-cycles
  (`fourCycle_eq`); and each step is `mul_left_cancel₀` plus `linear_combination`.
- Symmetry: the six one-flip patterns reduce to one lemma (`core_flip`) by renaming `x, y, z`
  and replacing `B` by `Bᵀ`. The hypotheses of `core_flip` are stated as cycle equations
  (invariant under diagonal similarity), and the rescaling happens inside it, so that `Bᵀ` can be
  passed in.

Step 4, `GenericDiagonal.lean`: done (third 2026-11-21 session).
- `offDiagNeZero_adjugate_genericCharmatrix` (Hartfiel–Loewy): **done**, via `HartfielLoewy.lean`.
  The permutation expansion in the old hint was not needed: the coefficient lemma reduces it to
  `adj(A[V])ᵢⱼ ≠ 0` over `𝔽`, and ordering `V` along a shortest path makes that a triangular
  minor.
- `det_adjugate_principalSubmatrix` (Jacobi): **done**, ported from `anders-jacobi` into
  `Jacobi.lean` (moved out of `GenericDiagonal.lean`; same name and statement).
- `adjugate_cutTranspose_diagSimilar` (Lemma 2.13): **done** (third 2026-11-21 session), in
  `AdjugateCut.lean`. The earlier hint (Schur-complement inverse plus rank-one update) was not
  needed. What was used instead:
  - **One perturbation only**, for `det_fromBlocks_vecMulVec`. For invertible `M`, `N` it is
    `det_fromBlocks₁₁` plus Mathlib's `det_add_replicateCol_mul_replicateRow`. Then
    `M ↦ charmatrix (−M)`, `N ↦ charmatrix (−N)` over `R[t]`, localize at the product of their
    determinants, set `t = 0`.
  - **Cross blocks by row linearity.** For `i ∈ X`, `j ∉ X`:
    `det (A.updateRow j (A j + eᵢ)) = det A + adj(A) i j` (`det_updateRow_add`, `adjugate_apply`).
    The new matrix differs from `A` only in `A[Xᶜ, X]`, by `single j i 1`, so the block formula
    applied to both gives the entry. No inverse formula is needed.
  - **Diagonal blocks by `det_cutTranspose`.** For `i, j ∈ X`,
    `ct_X(A).updateRow j eᵢ = ct_X(A.updateRow j eᵢ, update p j 0, q, u, v)`, so
    `adj(ct) i j = adj(A) i j`. The `Xᶜ` block follows from `cutTranspose_compl` and
    `adjugate_transpose`.
  - The cross blocks of `ct_X(A)` are the cross-block formula applied to `ct_X(A)` itself (its
    blocks are `M`, `Nᵀ`, `p uᵀ`, `q vᵀ`).

## Helper lemmas

All the planned helpers exist now. The restriction API for §3 is `HasCutIn` with
`hasCut_principalSubmatrix_iff` (cut sets lift from `↥U` to `n` by
`Finset.map (Function.Embedding.subtype _)`, and come back by `X.subtype (· ∈ U)`), plus
`OffDiagNeZero.principalSubmatrix` and `PrincipalMinorEquivalent.principalSubmatrix`. Lemma 3.9
uses diagonal similarity of principal submatrices only through `DiagSimilar.cycle_eq` and
`DiagEquivalent.cycle_eq`; Claim 3.8 uses `DiagSimilar.cutTranspose` on `A[S̄ + s]` directly.

## Lean notes

- **Dropping invertibility.** `det_cutTranspose` shows a reusable pattern. Perturb by `t • 1` over
  `Polynomial R` so that the relevant block is `charmatrix (-M)`, hence monic. Map into
  `Localization.Away f`, which is injective by `Polynomial.Monic.mem_nonZeroDivisors` and
  `IsLocalization.injective`. Apply the invertible case, then specialize with
  `Polynomial.evalRingHom 0`. This is lighter than the generic-matrix (`mvPolynomialX`) trick
  when the matrix has constrained entries.
- **Block decompositions.** Reindex by `Equiv.sumCompl (· ∈ X)` and `det_submatrix_equiv_self`,
  then state the block form explicitly as `fromBlocks …` and prove it by `ext (i | i) (j | j)`.
  Proving each of the four cases separately works better than one `simp` call with all the
  factorization hypotheses, because the hypotheses' membership arguments differ by case.
  Without reindexing, `finsetSubmatrix_mul` splits a product along `X ⊔ Xᶜ` directly on
  `finsetSubmatrix` blocks (this is how the nullity theorem is proved).
- **`Xᶜ` needs `Fintype n`.** `Finset` complement uses the `Fintype` instance, so
  `omit [Fintype n] in` fails ("cannot omit referenced section variable") on any statement that
  mentions `Xᶜ`.
- **`compl_compl` inside dependent types.** `simp only [compl_compl]` cannot rewrite `Xᶜᶜ` in
  `(M.finsetSubmatrix Xᶜ Xᶜᶜ).rank`, because the index type depends on it; `rw [compl_compl]` works.
- **`principalSubmatrix` is an `abbrev`.** A lemma stated with `principalSubmatrix X` does not
  `rw` a term displayed as `finsetSubmatrix X X`; state block helpers with `finsetSubmatrix`.
  `simp` on a goal `(…).finsetSubmatrix S T i j = …` can loop; `change` to the entry form first.
- **`IsIrred` is an `abbrev` for Mathlib's `Matrix.IsIndecomposable`**, so `intro` on an
  `IsIrred` goal unfolds the block-triangular definition. For irreducibility proofs use
  `by_contra hred` and `isReducible_iff_exists_set` (or the `finset` version). These need
  `[Finite n]`: `IsIndecomposable` is vacuously true for infinite `n`. A lemma that used to
  `omit [Fintype n]` takes `[Finite n]` instead, which the `unusedFintypeInType` linter prefers.
- **Small index types.** `rcases hx i with rfl | rfl | rfl` for three indices `i j k`, then
  `first | contradiction | linear_combination h₁ | linear_combination h₂`, handles all 27 cases
  quickly (`cycle_three_of_cycles`). Explicit `2 × 2` and `3 × 3` determinants on arbitrary index
  types come from `Equiv.ofBijective` of `![…]` and `Fintype.bijective_iff_injective_and_card`.
- **No `Fintype` instance trouble arose** when lemmas are stated for a general `[Fintype m]` and
  applied at `↥S`. The instance unifies from the goal.
- **`simp only [h]` does not unfold `PrincipalMinorEquivalent`.** Use
  `Finset.sum_congr rfl fun T _ ↦ by rw [h T]`.
- **Deprecated in this Mathlib:** `if_pos`/`if_neg`/`if_false` (use `↓reduceIte` or `simp`),
  `push_neg` (use `push Not`, or `simp only [not_exists, not_not]`),
  `Finsupp.finset_sum_apply` (now `Finsupp.finsetSum_apply`), `Set.mem_setOf_eq` (now
  `Set.mem_ofPred_eq`) and `MvPolynomial.coeff_zero`.
- **Missing from Mathlib** (proved here): the nullity theorem, `Matrix.rank_eq_zero_iff` over a
  field, and `adj = det • inv` in that form. Mathlib's matrix determinant lemma
  (`det_add_replicateCol_mul_replicateRow`) needs `IsUnit A.det` and carries a TODO for the general
  `det (A + u vᵀ) = det A + vᵀ adj(A) u`. That general form is the case `M = 1` (`m = Unit`) of
  `det_fromBlocks_vecMulVec` combined with `det_fromBlocks_one₁₁`, so it is a possible Mathlib
  contribution.
- **Universe-polymorphic local `have`s break the build.** A helper like
  `have h {a b : Type*} … := …` inside a proof makes the declaration fail with
  `AddConstAsyncResult.commitConst: constant has level params […] but expected […]`. State such
  helpers at the concrete types instead, once per use.
- **Annotate both coercions in `submatrix`.** In a `have` that equates two
  `A.submatrix ((↑) : X → n) (↑)`, the column index type is undetermined ("cannot coerce x to
  type n"). Write `A.submatrix ((↑) : X → n) ((↑) : X → n)`. In theorem statements it is
  usually inferred from a later `adjugate` or `*ᵥ`.
- **`single_mulVec`** produces `Function.update 0 i x`. `rw [← Pi.single]` folds it, so that
  `dotProduct_single` applies.
- **`det_unique`** rewrites the first determinant it finds, which may be the wrong one; pass the
  matrix, e.g. `det_unique (1 + _)`.
- **Two `Fintype` instances on `↥S`.** `twoBlockTriangular_det` produces `toSquareBlockProp`
  blocks whose `det` uses `Subtype.fintype`, while `principalSubmatrix S` uses
  `Finset.Subtype.fintype`. `rw [det_smul]` then fails ("synthesized type class instance is not
  definitionally equal"). Convert the block with `Basic.lean`'s `det_principalSubmatrix` first,
  then compute. The `· ∉ S` block is indexed by `{a // ¬a ∈ S}`, not `↥Sᶜ`: reindex with
  `Equiv.subtypeEquivRight fun _ ↦ Finset.mem_compl` and `det_submatrix_equiv_self`.
- **Shortest paths without splicing.** Walks are functions `f : ℕ → n` with `f 0 = i`, `f ℓ = k`
  and nonzero entries along the way; no `Quiver` is involved. Reachability of every vertex comes
  from `isReducible_iff_exists_set` applied to the set of unreachable vertices. Define the
  distance `d k := Nat.find` (a walk of length `ℓ` from `i` to `k` exists). Truncating a shortest
  walk to `l` at step `d l - 1` gives a predecessor at distance `d l - 1`. Walking back from `j`
  gives a path with `d (f s) = s`, which yields both injectivity and the absence of shortcuts. Use
  `f : ℕ → n` rather than `Fin (m+1) → n` while building it.
- **`Equiv.ofBijective` through a subtype coercion.** `simp [Equiv.ofBijective_apply]` does not
  unfold `↑(e t)`. State `have he (t) : (e t : n) = f t := rfl` and `rw [he]`. Entries of
  `A.principalSubmatrix S x y` need `change A x y` before rewriting under the coercion.
- **Deprecated:** `det_of_lowerTriangular` (now `det_of_isLowerTriangular`, with
  `IsLowerTriangular` an abbreviation for `BlockTriangular toDual`) and `Fin.coe_castSucc` (now
  `Fin.val_castSucc`).
- **Declaration order in `GenericDiagonal.lean`.** `adjugate_cutTranspose_diagSimilar` now sits
  after `IsIrred.adjugate` (its proof uses it), just before `CutSeq.of_adjugate_add_diagonal`.
- **Name clash to avoid.** `LEAN_Warmup/ClaudeMathlib.lean` has a sorried `Matrix.coeff_detpoly`,
  in a different form. The CGGR lemma is named `coeff_detpoly_compl` so that the two libraries
  can be imported together. The 2026-11-22 names were checked against `DetPoly/` and
  `LEAN_Warmup/`: no clashes.
- **Style linters only run under `lake build`.** `lake env lean <file>` reports errors and the
  unused-variable/section-variable linters, but not `longLine`, `style.show`, `haveILetI` or
  `unusedDecidableInType`. Run `lake build DetPoly.CGGR` before reporting a file as clean.
- **`U \ {a, b} \ P` does not parse** ("unexpected token '\'"). Write `(U \ {a, b}) \ P`.
- **Dot notation picks the first explicit argument of the right type.** For
  `HasCut.cutTranspose_of_subset`, which takes two `HasCut` hypotheses, `hY.cutTranspose_of_subset`
  fills the first one. Put the hypothesis you want to dot on first (here `hY : A.HasCut Y`).
- **`show` that changes the goal** (for instance inside `first | … | (show …; tac)`) triggers
  `linter.style.show`; use `change`.
- **`rcases h with rfl | h` and later `simp only [h]`.** After `rfl` the name `h` is gone in that
  branch, so a shared `<;> simp only [… h …]` fails. Write the branches separately.
- **Membership goals after `simp only [Finset.mem_insert]`** often contain `x = x`, already
  rewritten to `True`; `.inl rfl` then fails. Close such components with `by simp`.
- **Entries of a principal submatrix at named points.** With `set a' : ↥U := ⟨a, _⟩`, a type
  ascription `have e : B a b * B s t = … := hc.2.2.1 a' ha s' hs b' hb t' ht` checks the
  definitional unfolding, and `linear_combination e` then works on `B`. Do not rely on `ring`
  to identify `B.principalSubmatrix U a' b'` with `B a b`.

## Existing infrastructure to reuse

- `DetPoly/Basic.lean`: `finsetSubmatrix`, `principalSubmatrix`, `mvCharmatrix`, `detpoly`.
- `DetPoly/Cut.lean`: `HasCut`, `HasCut.compl`, `rank_le_one_iff_eq_vecMulVec`.
- `DetPoly/CutTranspose.lean`: `cutTranspose`, `collapseCompl`, `HasCut.exists_factors`, and the
  "harmlessness" criteria `IsIrred.diagEquivalent_cutTranspose_iff`.
- `DetPoly/Gluing.lean`: `diagSimilar_transpose_iff_collapseCompl` and relatives.
- `DetPoly/DiagSimilar.lean`: `DiagSimilar`, `DiagEquivalent`, `diagSimilar_iff_forall_apply`.
- `DetPoly/IrreducibleMatrix.lean`: `IsIrred` (an `abbrev` for `Matrix.IsIndecomposable`),
  `isReducible_iff_exists_set`, `IsIrred.exists_ne_zero`.
- `DetPoly/DesnanotJacobi.lean`: Desnanot–Jacobi, and the generic-matrix technique.

No file outside `DetPoly/CGGR/` was edited in the 2026-11-21 and 2026-11-22 sessions, except the
root import list `DetPoly/CGGR.lean` (now also imports `DetPoly.CGGR.Invariance`,
`DetPoly.CGGR.AdjugateCut`, `DetPoly.CGGR.Jacobi`, `DetPoly.CGGR.HartfielLoewy`,
`DetPoly.CGGR.CutCalculus`, `DetPoly.CGGR.PairCut` and `DetPoly.CGGR.BaseCaseFour`, and its
docstring was updated). The Jacobi port did not touch `DetPoly/DesnanotJacobi.lean` or merge
`anders-jacobi`.

On 2026-12-02, `DetPoly/IrreducibleMatrix.lean` was switched from strong connectivity of a
nonzero-entry quiver (`toQuiver'`, now deleted) to Mathlib's `Matrix.IsIndecomposable`, keeping
the names `IsIrred` and `IsReducible`. The project no longer uses `Quiver`.

The user wrote these files. Prefer putting new material in `DetPoly/CGGR/`. If you must edit one
of them, say so in your report.

## Rules

- **No shortcuts.** Do not add `axiom`s and do not use `native_decide`. Do not weaken a statement
  so that it becomes provable.
- **If a statement is wrong,** demonstrate it with a counterexample, in Lean or numerically. Fix it
  minimally, and record the change in the module docstring and in this file, as was done for
  Lemma 2.15.
- **Report only what the build shows.** Give the `sorry` count from a real build, and use
  `#print axioms` for anything you call proved. A previous AI attempt reported its status for
  files that did not compile. A file that no library root imports is never built by `lake build`
  or CI. `DetPoly/CGGR` is imported now, so keep it that way.
- **Checking work.**
  - Check a single file with `lake env lean <file>` or the Lean LSP.
  - Modules that import a changed file need `lake build DetPoly.CGGR`, because the module system
    reads `.olean`s.
  - Fix linter warnings. In particular, use `omit [Fintype n] in` when the unused-section-variable
    linter fires.
- **Style.** Every file starts with `module`, uses `public import` and opens
  `@[expose] public section`. Follow Mathlib style and give main results docstrings. CGGR files
  carry `Authors: Claude`.
- **Never import the counterexample files.** Do not add `LEAN_Warmup/Anders/Counterexample.lean`
  or `CounterexampleFamily.lean` to any import list. They deliberately restate core names, which
  would clash.
- **Git.** Everything under `DetPoly/CGGR/` is uncommitted on branch `anders-cggrfast`. Do not
  commit, push or merge branches unless the user asks.
- **Mathlib.** If something looks worth contributing to Mathlib, tell the user. Mathlib requires
  Zulip and GitHub text to be written by a human and AI use to be disclosed, so do not draft posts.

## Suggested order

1. ~~Steps 1 and 2, the helper lemmas, the nullity theorem, Lemmas 2.6 and 2.15, the descent~~
   (done).
2. ~~Lemma 2.13 via the exact identity~~ (done).
3. ~~Jacobi from `anders-jacobi`, and Hartfiel–Loewy~~ (done).
4. ~~`cggr_core`~~ (done 2026-11-22).
5. ~~`BaseCaseFour`~~ (done, later 2026-11-22 session). Only Loewy remains; do not start it
   unless asked.
6. Possible cleanups: drop the unused hypotheses `_hB` of `cggr_core` and of Lemma 2.15, and the
   unused `collapseCompl` gluing lemmas in `Induction.lean` (check with the user first).
