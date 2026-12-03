/-
Copyright (c) 2026 University of Washington Math AI Lab. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anders Lewis
-/
module

public import DetPoly.Cut
public import DetPoly.DiagSimilar
public import DetPoly.IrreducibleMatrix

/-!
# Cut-transposes and diagonal equivalence

Write a matrix with a cut `X` as `A[X,Xᶜ] = p qᵀ` and `A[Xᶜ,X] = u vᵀ`. Its cut-transpose keeps
`A[X,X]`, transposes `A[Xᶜ,Xᶜ]` and swaps the factors (Al Ahmadieh, Lemma 4.5; Chatterjee–Ghosh–
Gurjar–Raj, Definition 2.10):
`ct_X(A) = [[A[X,X], p uᵀ], [q vᵀ, A[Xᶜ,Xᶜ]ᵀ]]`.

Whether `ct_X(A)` is diagonally equivalent to `A` is decided one side of the cut at a time.
Keeping a side `S` and collapsing `Sᶜ` to a single vertex gives the bordered matrix
`[[A[S,S], e], [fᵀ, 0]]` (`Matrix.collapseCompl`), where `e` and `f` are the factors through
which `S` exits to and is entered from `Sᶜ`. Call the side *clean* if this matrix is diagonally
similar to its transpose (over the algebraic closure: diagonally symmetrizable).

## Main results

* `Matrix.diagSimilar_cutTranspose_iff`: `ct_X(A) ~DS A` iff the `Xᶜ`-side is clean.
* `Matrix.diagSimilar_cutTranspose_transpose_iff`: `ct_X(A) ~DS Aᵀ` iff the `X`-side is clean.
* `Matrix.IsIrred.diagEquivalent_cutTranspose_iff`: for irreducible `A` with a cut `X`,
  `ct_X(A) ~DE A` iff one of the two sides is clean.

## Implementation notes

The factors are arguments rather than chosen, so the results hold for every rank-one
factorization; `Matrix.HasCut.exists_factors` provides one. Following the project convention,
they are total functions `n → 𝔽` with hypotheses guarded by `i ∈ X`.
-/

@[expose] public section

namespace Matrix

variable {R 𝔽 n : Type*} [Fintype n] [DecidableEq n]

section Defs

variable [CommRing R]

/-- The cut-transpose `ct_X(A)` for the factorization `A[X,Xᶜ] = p qᵀ`, `A[Xᶜ,X] = u vᵀ`. It
keeps `A[X,X]`, transposes `A[Xᶜ,Xᶜ]`, and has cross blocks `p uᵀ` and `q vᵀ`. -/
def cutTranspose (A : Matrix n n R) (X : Finset n) (p q u v : n → R) : Matrix n n R :=
  fun i j ↦ if i ∈ X then (if j ∈ X then A i j else p i * u j)
    else (if j ∈ X then q i * v j else A j i)

/-- The side `S` of `A` with `Sᶜ` collapsed to the single vertex `none`: the bordered matrix
`[[A[S,S], e], [fᵀ, 0]]`, where `e` is the exit vector of `S` (the column factor of `A[S,Sᶜ]`)
and `f` is its entry vector (the row factor of `A[Sᶜ,S]`). -/
def collapseCompl (A : Matrix n n R) (S : Finset n) (e f : n → R) :
    Matrix (Option S) (Option S) R
  | some j, some k => A j k
  | some j, none => e j
  | none, some k => f k
  | none, none => 0

/-- Cut-transposing at `Xᶜ` (with the factors relabelled) gives the transpose. -/
theorem cutTranspose_compl (A : Matrix n n R) (X : Finset n) (p q u v : n → R) :
    A.cutTranspose Xᶜ u v p q = (A.cutTranspose X p q u v)ᵀ := by
  ext i j
  by_cases hi : i ∈ X <;> by_cases hj : j ∈ X <;> simp [cutTranspose, hi, hj, mul_comm]

end Defs

variable [Field 𝔽] {A : Matrix n n 𝔽} {X : Finset n} {p q u v : n → 𝔽}

/-- `ct_X(A)` is diagonally similar to `A` iff collapsing `X` to a point leaves a matrix that is
diagonally similar to its transpose. -/
theorem diagSimilar_cutTranspose_iff
    (hpq : ∀ i ∈ X, ∀ j ∉ X, A i j = p i * q j) (huv : ∀ i ∈ X, ∀ j ∉ X, A j i = u j * v i)
    (hp : ∃ i ∈ X, p i ≠ 0) :
    DiagSimilar (A.cutTranspose X p q u v) A ↔
      DiagSimilar (A.collapseCompl Xᶜ u q) (A.collapseCompl Xᶜ u q)ᵀ := by
  simp only [diagSimilar_iff_forall_apply, Units.val_inv_eq_inv_val]
  constructor
  · rintro ⟨d, hd⟩
    obtain ⟨i₀, hi₀, hpi₀⟩ := hp
    -- `u k = d i₀ q k / d k`, from row `i₀` of the `(X, Xᶜ)` block
    have hu : ∀ k ∉ X, u k = d i₀ * q k * (d k : 𝔽)⁻¹ := fun k hk ↦ by
      have h := hd i₀ k
      simp only [cutTranspose, hi₀, hk, ite_true, ite_false, hpq i₀ hi₀ k hk] at h
      apply mul_left_cancel₀ hpi₀
      rw [h]; ring
    refine ⟨fun a ↦ (Option.elim a (d i₀) (fun j ↦ d j))⁻¹, ?_⟩
    rintro (_ | ⟨j, hj⟩) (_ | ⟨k, hk⟩) <;>
      simp only [collapseCompl, transpose_apply, Option.elim, Units.val_inv_eq_inv_val, inv_inv]
    · ring
    · rw [hu k (Finset.mem_compl.1 hk)]; field_simp
    · rw [hu j (Finset.mem_compl.1 hj)]; field_simp
    · have h := hd k j
      simp only [cutTranspose, Finset.mem_compl.1 hj, Finset.mem_compl.1 hk, ite_false] at h
      rw [h]; field_simp
  · rintro ⟨e, he⟩
    have hu : ∀ (k : n) (hk : k ∉ X),
        u k = e (some ⟨k, Finset.mem_compl.2 hk⟩) * q k * (e none : 𝔽)⁻¹ := fun k hk ↦ by
      simpa [collapseCompl] using he (some ⟨k, Finset.mem_compl.2 hk⟩) none
    refine ⟨fun i ↦ if h : i ∈ X then (e none)⁻¹ else (e (some ⟨i, Finset.mem_compl.2 h⟩))⁻¹,
      fun i j ↦ ?_⟩
    by_cases hi : i ∈ X <;> by_cases hj : j ∈ X <;>
      simp only [cutTranspose, hi, hj, dite_true, dite_false, ite_true, ite_false,
        Units.val_inv_eq_inv_val, inv_inv]
    · field_simp
    · rw [hpq i hi j hj, hu j hj]; field_simp
    · rw [huv j hj i hi, hu i hi]; field_simp
    · have h := he (some ⟨j, Finset.mem_compl.2 hj⟩) (some ⟨i, Finset.mem_compl.2 hi⟩)
      simp only [collapseCompl, transpose_apply] at h
      rw [h]; field_simp

/-- `ct_X(A)` is diagonally similar to `Aᵀ` iff collapsing `Xᶜ` to a point leaves a matrix that
is diagonally similar to its transpose. -/
theorem diagSimilar_cutTranspose_transpose_iff
    (hpq : ∀ i ∈ X, ∀ j ∉ X, A i j = p i * q j) (huv : ∀ i ∈ X, ∀ j ∉ X, A j i = u j * v i)
    (hu : ∃ j ∉ X, u j ≠ 0) :
    DiagSimilar (A.cutTranspose X p q u v) Aᵀ ↔
      DiagSimilar (A.collapseCompl X p v) (A.collapseCompl X p v)ᵀ := by
  have h := diagSimilar_cutTranspose_iff (A := A) (X := Xᶜ) (p := u) (q := v) (u := p) (v := q)
    (fun i hi j hj ↦ huv j (by simpa using hj) i (Finset.mem_compl.1 hi))
    (fun i hi j hj ↦ hpq j (by simpa using hj) i (Finset.mem_compl.1 hi))
    (by simpa using hu)
  rw [compl_compl, cutTranspose_compl] at h
  rw [← h]
  exact ⟨fun h' ↦ by simpa using h'.transpose, fun h' ↦ by simpa using h'.transpose⟩

/-- `ct_X(A)` is diagonally equivalent to `A` iff one of the two sides of the cut is clean. -/
theorem diagEquivalent_cutTranspose_iff
    (hpq : ∀ i ∈ X, ∀ j ∉ X, A i j = p i * q j) (huv : ∀ i ∈ X, ∀ j ∉ X, A j i = u j * v i)
    (hp : ∃ i ∈ X, p i ≠ 0) (hu : ∃ j ∉ X, u j ≠ 0) :
    DiagEquivalent (A.cutTranspose X p q u v) A ↔
      DiagSimilar (A.collapseCompl Xᶜ u q) (A.collapseCompl Xᶜ u q)ᵀ ∨
        DiagSimilar (A.collapseCompl X p v) (A.collapseCompl X p v)ᵀ := by
  rw [DiagEquivalent, diagSimilar_cutTranspose_iff hpq huv hp,
    diagSimilar_cutTranspose_transpose_iff hpq huv hu]

/-- A cut gives rank-one factorizations `A[X,Xᶜ] = p qᵀ` and `A[Xᶜ,X] = u vᵀ`. -/
theorem HasCut.exists_factors (h : A.HasCut X) :
    ∃ p q u v : n → 𝔽, (∀ i ∈ X, ∀ j ∉ X, A i j = p i * q j) ∧
      ∀ i ∈ X, ∀ j ∉ X, A j i = u j * v i := by
  obtain ⟨-, -, h₁, h₂⟩ := h
  obtain ⟨p, q, hpq⟩ := (rank_le_one_iff_eq_vecMulVec _).1 h₁
  obtain ⟨u, v, huv⟩ := (rank_le_one_iff_eq_vecMulVec _).1 h₂
  refine ⟨fun i ↦ if hi : i ∈ X then p ⟨i, hi⟩ else 0,
    fun j ↦ if hj : j ∈ Xᶜ then q ⟨j, hj⟩ else 0,
    fun j ↦ if hj : j ∈ Xᶜ then u ⟨j, hj⟩ else 0,
    fun i ↦ if hi : i ∈ X then v ⟨i, hi⟩ else 0, fun i hi j hj ↦ ?_, fun i hi j hj ↦ ?_⟩
  · simpa [hi, hj, vecMulVec_apply] using congrFun₂ hpq ⟨i, hi⟩ ⟨j, Finset.mem_compl.2 hj⟩
  · simpa [hi, hj, vecMulVec_apply] using congrFun₂ huv ⟨j, Finset.mem_compl.2 hj⟩ ⟨i, hi⟩

/-- **Harmlessness criterion.** For an irreducible `A` with a cut `X` and any rank-one
factorization of the cross blocks, `ct_X(A)` is diagonally equivalent to `A` iff collapsing one
side of the cut to a point leaves a matrix that is diagonally similar to its transpose. -/
theorem IsIrred.diagEquivalent_cutTranspose_iff (hA : A.IsIrred) (hX : A.HasCut X)
    (hpq : ∀ i ∈ X, ∀ j ∉ X, A i j = p i * q j) (huv : ∀ i ∈ X, ∀ j ∉ X, A j i = u j * v i) :
    DiagEquivalent (A.cutTranspose X p q u v) A ↔
      DiagSimilar (A.collapseCompl Xᶜ u q) (A.collapseCompl Xᶜ u q)ᵀ ∨
        DiagSimilar (A.collapseCompl X p v) (A.collapseCompl X p v)ᵀ := by
  have hXne : X.Nonempty := Finset.card_pos.1 (by have := hX.1; omega)
  have hXcne : Xᶜ.Nonempty := Finset.card_pos.1 (by have := hX.2.1; omega)
  refine Matrix.diagEquivalent_cutTranspose_iff hpq huv ?_ ?_
  · obtain ⟨i, hi, j, hj, hij⟩ := hA.exists_ne_zero hXne hXcne
    rw [hpq i hi j hj] at hij
    exact ⟨i, hi, left_ne_zero_of_mul hij⟩
  · obtain ⟨j, hj, i, hi, hji⟩ := hA.exists_ne_zero hXcne (by rwa [compl_compl])
    rw [Finset.mem_compl] at hj
    rw [Finset.mem_compl, not_not] at hi
    rw [huv i hi j hj] at hji
    exact ⟨j, hj, left_ne_zero_of_mul hji⟩

end Matrix

end
