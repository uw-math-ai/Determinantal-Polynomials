/-
Copyright (c) 2026 University of Washington Math AI Lab. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import DetPoly.CGGR.Statement

/-!
# Comparator challenge for CGGR Theorem 1.1

The trusted statements that `lake comparator` (configured by `comparator.json` at the repository
root) judges `DetPoly/CGGR/Main.lean` against. They restate `CGGR.theorem_1_1` and
`CGGR.theorem_1_1_of_loewy` with `sorry`, with the same names, universes and binders, on top of
the definitions in `DetPoly/CGGR/Statement.lean`, which is the only project file imported here.

A pass means that, in `DetPoly.CGGR.Main`,

* `CGGR.theorem_1_1` proves Theorem 1.1 unconditionally, Loewy's theorem included (the proof in
  `DetPoly/Loewy/`), and
* `CGGR.theorem_1_1_of_loewy` proves it from the hypothesis `LoewyTheorem`,

both using only `propext`, `Quot.sound` and `Classical.choice` (so no `sorryAx` and no new
axioms), and that both are accepted by Lean's kernel (with `--paranoid`, also by
`leanchecker-paranoid`, `lean4lean`, `nanoda`, `con-leche` and `con-ron`). What remains to audit by
hand is `Statement.lean`: that its definitions say what the paper says. `LoewyTheorem` matters
only for the conditional statement.

This file is in the `Audit` library, which is not a default target and is never imported: its
declarations have the same names as the real theorems. Run, from a fresh clone on Linux with
`bwrap`:

```
lake exe cache get
lake comparator --paranoid
```
-/

public section

namespace CGGR

universe u v

/-- **CGGR Theorem 1.1**, unconditionally. The challenge: proved in `DetPoly.CGGR.Main`. -/
theorem theorem_1_1 : Theorem_1_1.{u, v} := by
  sorry

/-- **CGGR Theorem 1.1**, assuming Loewy's theorem. The challenge: proved in
`DetPoly.CGGR.Main`. -/
theorem theorem_1_1_of_loewy (hL : LoewyTheorem.{u, max u v}) : Theorem_1_1.{u, v} := by
  sorry

end CGGR
