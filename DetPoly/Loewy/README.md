# Loewy (1986), Theorem 1: formalized

**Status (2026-12-03): proved, no `sorry`.**

```
#print axioms Matrix.Loewy.loewyNoCut   -- [propext, Classical.choice, Quot.sound]
#print axioms CGGR.theorem_1_1          -- [propext, Classical.choice, Quot.sound]
```

* `Matrix.Loewy.loewyNoCut : Matrix.LoewyNoCut.{u, v}` (`Main.lean`) is the hypothesis of that
  name in `DetPoly/CGGR/Hypotheses.lean`: an irreducible matrix of size `≥ 4` without cuts is
  diagonally equivalent to every matrix with the same principal minors (over any field).
* `DetPoly/CGGR/Theorems.lean` uses it as `Matrix.loewyNoCut_holds` (which used to be the
  `sorry` frontier), so `CGGR.theorem_1_1` (the statement of the audit file
  `DetPoly/CGGR/Statement.lean`) and `Matrix.cggr_theorem_1_1` are unconditional. `lake comparator`
  checks `CGGR.theorem_1_1` (and the conditional `CGGR.theorem_1_1_of_loewy`) against
  `Audit/CGGRChallenge.lean`.

Source: `Loewy.pdf` at the repository root (LAA 78 (1986) 23–64). This directory imports CGGR
infrastructure (generic transform, nullity theorem, CGGR Lemma 3.1, cycle lemmas), but none of
`CGGR.Theorems`, `CGGR.Main`, so `CGGR.Theorems` can import `DetPoly.Loewy.Main` without a cycle.

## Files

| File | Contents |
|---|---|
| `Main.lean` | Loewy's proof of Theorem 1 (p. 50): `loewy_aux` (induction on `n`, fields in `Type (max u w)`), `diagEquivalent_of_three` (the step), `loewyNoCut` (via `ULift`) |
| `PairSwap.lean` | The pair-swap theorem (replaces Theorems 2–4, Lemmas 2–4; see below) |
| `SForm.lean` | `S₁`, `S₂`; Lemma 5(a) `diagSimilar_of_three`; `diagEquivalent_or_hasCut` (`a, b ∈ S₁`, `c ∈ S₂ \ {a, b}` ⇒ `P ~DE Q` or a cut) |
| `BadIndex.lean` | Bad indices (Remark A.3); Lemma 6 `isBad_of_hasCut` |
| `Family.lean` | Abstract Loewy families (`IsLoewyFamily`: Lemma 1 / Remarks A.1, A.2), witnesses, `complFam` |
| `AppendixA1.lean` | Lemmas A.1(i), A.1(ii), A.2, A.3, A.4, A.5 |
| `AppendixA6.lean` | Lemma A.6, minimal witnesses, Lemmas A.7, A.8 |
| `AppendixA9.lean` | Lemma A.9 (`StableSystem`, `A9`) |
| `AppendixThm.lean` | Theorem A.1 for families: case `n = 5`, (a.4) `A1_key`, final bound `card_bad_le_family` |
| `Appendix.lean` | Lemma 1 for matrices (`rankOneOn_inter`, `rankOneOn_union`), Theorem A.1 for matrices `card_isBad_le` |

## Where the proof follows Loewy and where it does not

Followed: the overall induction of Theorem 1 (generic transform `G = (A + X)⁻¹`, at least three
indices `i` with `G(i)` cut-free, induction on those, Lemma 5, conclusion over `𝔽(x)`, descent to
`𝔽`); the Appendix's structure (Lemmas A.1–A.9, (a.4), (a.7), Theorem A.1), mostly argument by
argument.

Departures:

1. **Theorems 2, 3, 4 and Lemmas 2, 3, 4** (pp. 25–30, 33–50) are replaced by `pairSwap`. If
   `a, b ∈ S₁` and `c ∈ S₂ \ {a, b}`, rescaling columns makes `G` symmetric away from row and
   column `c` and the pair `(a, b)`, and then `H` is diagonally similar to the matrix with
   `G a b`, `G b a` exchanged (`SForm.lean`). The pair-swap theorem says that this forces a cut
   separating `{a, b}` from `c`, or a symmetry giving `G ~DE H`. It is proved by induction,
   pivoting at a transcendental diagonal entry (Schur complement over `RatFunc F`). This also
   covers `S₁ ∩ S₂ ≠ ∅` (e.g. `S₁ = {1,2}`, `S₂ = {2,3}`), a case Loewy's Theorem 4 (which assumes
   `S₂ = {i₃}` exactly) does not state. Sanity check (sympy, not used): for `α = {a,b,c} ∪ T`,
   `det S[α] - det swap(S)[α] = -(S a b - S b a) · det [S[·,c] | S[c,·]ᵀ | S[{a,b} ∪ T, T]]`.
2. **Lemma 6** uses the nullity theorem for the Schur complement of `A + X` at `i` (whose inverse
   is `G(i)`) and a transcendence argument, instead of Hartfiel–Loewy's Theorem 2 / Corollary 2 of
   [8] plus Lemma 1.
3. **Lemma 5** is proved directly (cycle products), and the base case `n = 4` uses CGGR Lemma 3.1
   (already in the repo) instead of Hartfiel–Loewy's Theorem 5.
4. **Appendix:** `rank ≤ 1` in place of `= 1` (Lemma 1 holds in this form for irreducible `A`);
   stability is stated symmetrically (side of `i` not containing `j` disjoint from the side of `j`
   not containing `i`, which is equivalent to Loewy's definition); in Lemma A.7 the minimality step
   is shortened; `A4_a` shows directly that the auxiliary index `a` is good, which shortens the
   proof of A.5; the case `n = 5` uses Lemma A.6.
5. **The last subcase of Theorem A.1** (`A1_hard`: `|β₁| = 2`, other minimal sides `≥ 3`,
   `|𝓑₁| ≥ 3`). We delete `i₁` and `y'` as Loewy does, and check the side sizes his way. For
   hypothesis (iii) of Lemma A.9 (Loewy, pp. 61–63) we give a shorter argument. Two closure steps
   with `{i₁} ∪ β₁` and `{i₁} ∪ α₁` give complementary members of the family, unless `i₁` lies in
   the second set. In that case Lemma A.8 and stability of the two remaining indices give a
   contradiction (see the docstring).
