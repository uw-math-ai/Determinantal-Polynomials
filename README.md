# Determinantal Polynomials

Lean 4 formalization of Theorem 1.1 from Chatterjee, Ghosh, Gurjar and Raj,
[*Characterizing and Testing Principal Minor Equivalence of Matrices*](https://arxiv.org/abs/2410.01961).

This formalization is largely generated over several autonomous runs using Claude Opus 5.5. See [`DetPoly/CGGR/Statement.lean`](DetPoly/CGGR/Statement.lean) for the statement being formalized, and [Checking the proof](#checking-the-proof) below for how to run Comparator on it. Otherwise, know much of this code hasn't been checked by a human and likely reflects bad Lean habits in the model being used.

## Checking the proof

`Statement.lean` imports only Mathlib and defines every notion in the theorem from Mathlib primitives, so it is the one file to read by hand. Comparator (`lake comparator`, part of Lake since Lean v4.35.0) checks the rest: that `CGGR.theorem_1_1` in [`DetPoly/CGGR/Main.lean`](DetPoly/CGGR/Main.lean) proves exactly the statement restated in [`Audit/CGGRChallenge.lean`](Audit/CGGRChallenge.lean), on top of `Statement.lean` alone; that it uses no axioms beyond `propext`, `Quot.sound` and `Classical.choice`; and that Lean's kernel accepts it. It checks the same for `CGGR.theorem_1_1_of_loewy`, the version that takes Loewy's theorem as a hypothesis. The configuration is [`comparator.json`](comparator.json).

Comparator runs the build in a sandbox, so it needs Linux with [bubblewrap](https://github.com/containers/bubblewrap) (`bwrap`) installed. It does not run on macOS, but a Linux VM works. From a fresh clone:

```
lake exe cache get
lake comparator --paranoid
```

`--paranoid` also replays the proof through independent kernels. The full run takes about 10 minutes.

This formalization is part of our group's work for the [UW Math AI lab](https://ai.math.uw.edu), Autumn 2026.

## Project Members

### Graduate Mentors

- Shaoda Ji
- Joe Rogge

### Mentees

- Nhi Bach
- David Javnozon
- Anders Lewis
- Liron Shani
- Grant Yang
