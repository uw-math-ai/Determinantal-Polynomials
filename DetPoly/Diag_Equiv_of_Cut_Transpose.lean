import Mathlib

/-!
# Diagonal equivalence of a cut-transpose

A formalization draft of Shaoda Ji, *Diagonal Equivalence of a Cut-Transpose*.

The index type `Sum α β` represents the partition `X ⊔ Xᶜ` without
choosing an ordering or introducing an arbitrary index permutation.
The matrix `original` has blocks `[E, u vᵀ; s tᵀ, F]`, while
`cutTranspose` has `[E, u sᵀ; v tᵀ, Fᵀ]`.

The two cases of diagonal equivalence are treated separately.
For the fixed rank-one factorization, a single nonzero coordinate
of `u` (respectively `s`) determines the scalar needed to normalize
the right (respectively left) diagonal factor.

Status: DRAFT — requires Lean/mathlib compilation; not kernel verified.
-/

namespace DetPoly.CutTranspose

open Matrix

variable {K : Type*} [Field K]
variable {α β : Type*}

noncomputable section

/-- A block matrix, with the cut indexed by `Sum.inl`. -/
def original (E : Matrix α α K) (F : Matrix β β K)
    (u t : α → K) (v s : β → K) :
    Matrix (Sum α β) (Sum α β) K
  | .inl i, .inl j => E i j
  | .inl i, .inr j => u i * v j
  | .inr i, .inl j => s i * t j
  | .inr i, .inr j => F i j

/-- The cut-transpose, for the displayed rank-one factors. -/
def cutTranspose (E : Matrix α α K) (F : Matrix β β K)
    (u t : α → K) (v s : β → K) :
    Matrix (Sum α β) (Sum α β) K
  | .inl i, .inl j => E i j
  | .inl i, .inr j => u i * s j
  | .inr i, .inl j => v i * t j
  | .inr i, .inr j => F j i

/-- Conjugation by a diagonal whose entries are specified by `d`. -/
def diagonalConjugate {ι : Type*} (d : ι → K) (A : Matrix ι ι K) :
    Matrix ι ι K := fun i j => d i * A i j * (d j)⁻¹

/-- Diagonal similarity, with invertibility expressed coordinatewise. -/
def DiagonallySimilar {ι : Type*} (A B : Matrix ι ι K) : Prop :=
  ∃ d : ι → K, (∀ i, d i ≠ 0) ∧ B = diagonalConjugate d A

/-- Diagonal equivalence includes similarity to the transpose. -/
def DiagonallyEquivalent {ι : Type*} (A B : Matrix ι ι K) : Prop :=
  DiagonallySimilar A B ∨ DiagonallySimilar A.transpose B

/-- A useful cancellation identity for diagonal conjugation. -/
private theorem unscale (a b d : K) (hd : d ≠ 0)
    (h : a = b * d⁻¹) : a * d = b := by
  calc
    a * d = (b * d⁻¹) * d := by rw [h]
    _ = b := by simp [hd]

/-- The converse cancellation identity. -/
private theorem rescale (a b d : K) (hd : d ≠ 0)
    (h : a * d = b) : a = b * d⁻¹ := by
  calc
    a = (a * d) * d⁻¹ := by simp [hd]
    _ = b * d⁻¹ := by rw [h]

/-- The condition on the right block is sufficient for similarity to A. -/
theorem similar_of_right_condition
    (E : Matrix α α K) (F : Matrix β β K)
    (u t : α → K) (v s Q : β → K)
    (hQ : ∀ j, Q j ≠ 0)
    (hQs : ∀ j, Q j * s j = v j)
    (hF : ∀ i j, F j i = Q i * F i j * (Q j)⁻¹) :
    DiagonallySimilar (original E F u t v s)
      (cutTranspose E F u t v s) := by
  let d : Sum α β → K := Sum.elim (fun _ => 1) Q
  refine ⟨d, ?_, ?_⟩
  · intro z
    cases z with
    | inl i => simp [d]
    | inr j => exact hQ j
  · funext i j
    cases i with
    | inl i =>
      cases j with
      | inl j => simp [diagonalConjugate, original, cutTranspose, d]
      | inr j =>
        change u i * s j = (1 : K) * (u i * v j) * (Q j)⁻¹
        have h : v j * (Q j)⁻¹ = s j := by
          calc
            v j * (Q j)⁻¹ = (Q j * s j) * (Q j)⁻¹  := by rw [hQs j]
            _ = s j := by rw [mul_comm (Q j) (s j)]; simp [hQ j]
        calc
          u i * s j = u i * (v j * (Q j)⁻¹) := by rw [h]
          _ = (1 : K) * (u i * v j) * (Q j)⁻¹ := by ring
    | inr i =>
      cases j with
      | inl j =>
        change v i * t j = Q i * (s i * t j) * (1 : K)⁻¹
        rw [← hQs i]
        ring
      | inr j => exact hF i j

/-- The condition on the left block is sufficient for similarity to Aᵀ. -/
theorem similar_transpose_of_left_condition
    (E : Matrix α α K) (F : Matrix β β K)
    (u t P : α → K) (v s : β → K)
    (hP : ∀ i, P i ≠ 0)
    (hPt : ∀ i, P i * t i = u i)
    (hE : ∀ i j, E i j = P i * E j i * (P j)⁻¹) :
    DiagonallySimilar (original E F u t v s).transpose
      (cutTranspose E F u t v s) := by
  let d : Sum α β → K := Sum.elim P (fun _ => 1)
  refine ⟨d, ?_, ?_⟩
  · intro z
    cases z with
    | inl i => exact hP i
    | inr j => simp [d]
  · funext i j
    cases i with
    | inl i =>
      cases j with
      | inl j => exact hE i j
      | inr j =>
        change u i * s j = P i * (s j * t i) * (1 : K)⁻¹
        rw [← hPt i]
        ring
    | inr i =>
      cases j with
      | inl j =>
        change v i * t j = (1 : K) * (u j * v i) * (P j)⁻¹
        have h : u j * (P j)⁻¹ = t j := by
          calc
            u j * (P j)⁻¹ = (P j * t j) * (P j)⁻¹  := by rw [hPt j]
            _ = t j := by rw [mul_comm (P j) (t j)]; simp [hP j]
        calc
          v i * t j = v i * (u j * (P j)⁻¹) := by rw [h]
          _ = (1 : K) * (u j * v i) * (P j)⁻¹ := by ac_rfl
      | inr j => simp [diagonalConjugate, original, cutTranspose, d]


/-! ## Necessity: diagonal similarity to the original matrix -/

/-- In the direct-similarity case, compare the upper-right block at
a nonzero coordinate of `u` and normalize the right diagonal factor. -/
theorem right_condition_of_similar
    (E : Matrix α α K) (F : Matrix β β K)
    (u t : α → K) (v s : β → K)
    (hu : ∃ i, u i ≠ 0)
    (hsim : DiagonallySimilar (original E F u t v s)
      (cutTranspose E F u t v s)) :
    ∃ Q : β → K, (∀ j, Q j ≠ 0) ∧
      (∀ j, Q j * s j = v j) ∧
      (∀ i j, F j i = Q i * F i j * (Q j)⁻¹) := by
  obtain ⟨d, hd, hmat⟩ := hsim
  let P : α → K := fun i => d (.inl i)
  let R : β → K := fun j => d (.inr j)
  have hP (i : α) : P i ≠ 0 := hd (.inl i)
  have hR (j : β) : R j ≠ 0 := hd (.inr j)
  have hF (i j : β) : F j i = R i * F i j * (R j)⁻¹ := by
    have h := congrArg (fun M : Matrix (Sum α β) (Sum α β) K =>
      M (.inr i) (.inr j)) hmat
    exact h
  have hUpper (i : α) (j : β) :
      (u i * s j) * R j = (P i * u i) * v j := by
    have h := congrArg (fun M : Matrix (Sum α β) (Sum α β) K =>
      M (.inl i) (.inr j)) hmat
    exact (unscale (u i * s j) (P i * (u i * v j)) (R j) (hR j) h).trans
      (by ring)
  obtain ⟨i₀, hi₀⟩ := hu
  have hRs (j : β) : R j * s j = P i₀ * v j := by
    have hh := hUpper i₀ j
    have hh' : u i₀ * (R j * s j) = u i₀ * (P i₀ * v j) := by
      calc
        u i₀ * (R j * s j) = (u i₀ * s j) * R j := by ring
        _ = (P i₀ * u i₀) * v j := hh
        _ = u i₀ * (P i₀ * v j) := by ring
    exact mul_left_cancel₀ hi₀ hh'
  let Q : β → K := fun j => (P i₀)⁻¹ * R j
  have hQ (j : β) : Q j ≠ 0 := mul_ne_zero (inv_ne_zero (hP i₀)) (hR j)
  have hQs (j : β) : Q j * s j = v j := by
    change ((P i₀)⁻¹ * R j) * s j = v j
    calc
      ((P i₀)⁻¹ * R j) * s j = (P i₀)⁻¹ * (R j * s j) := by ring
      _ = (P i₀)⁻¹ * (P i₀ * v j) := by rw [hRs j]
      _ = v j := by simp [hP i₀]
  refine ⟨Q, hQ, hQs, ?_⟩
  intro i j
  apply rescale (F j i) (Q i * F i j) (Q j) (hQ j)
  change F j i * ((P i₀)⁻¹ * R j) = ((P i₀)⁻¹ * R i) * F i j
  calc
    F j i * ((P i₀)⁻¹ * R j) = (P i₀)⁻¹ * (F j i * R j) := by ring
    _ = (P i₀)⁻¹ * (R i * F i j) := by
      rw [unscale (F j i) (R i * F i j) (R j) (hR j) (hF i j)]
    _ = ((P i₀)⁻¹ * R i) * F i j := by ring

/-! ## Necessity: diagonal similarity to the transpose -/

/-- In the transpose-similarity case, compare the upper-right block at
a nonzero coordinate of `s` and normalize the left diagonal factor. -/
theorem left_condition_of_transpose_similar
    (E : Matrix α α K) (F : Matrix β β K)
    (u t : α → K) (v s : β → K)
    (hs : ∃ j, s j ≠ 0)
    (hsim : DiagonallySimilar (original E F u t v s).transpose
      (cutTranspose E F u t v s)) :
    ∃ P : α → K, (∀ i, P i ≠ 0) ∧
      (∀ i, P i * t i = u i) ∧
      (∀ i j, E i j = P i * E j i * (P j)⁻¹) := by
  obtain ⟨d, hd, hmat⟩ := hsim
  let R : α → K := fun i => d (.inl i)
  let Q : β → K := fun j => d (.inr j)
  have hR (i : α) : R i ≠ 0 := hd (.inl i)
  have hQ (j : β) : Q j ≠ 0 := hd (.inr j)
  have hE (i j : α) : E i j = R i * E j i * (R j)⁻¹ := by
    have h := congrArg (fun M : Matrix (Sum α β) (Sum α β) K =>
      M (.inl i) (.inl j)) hmat
    exact h
  have hUpper (i : α) (j : β) :
      (u i * s j) * Q j = (R i * t i) * s j := by
    have h := congrArg (fun M : Matrix (Sum α β) (Sum α β) K =>
      M (.inl i) (.inr j)) hmat
    exact (unscale (u i * s j) (R i * (s j * t i)) (Q j) (hQ j) h).trans
      (by ring)
  obtain ⟨j₀, hj₀⟩ := hs
  have hRt (i : α) : R i * t i = Q j₀ * u i := by
    have hh := hUpper i j₀
    have hh' : (R i * t i) * s j₀ = (Q j₀ * u i) * s j₀ := by
      calc
        (R i * t i) * s j₀ = (u i * s j₀) * Q j₀ := hh.symm
        _ = (Q j₀ * u i) * s j₀ := by ring
    exact mul_right_cancel₀ hj₀ hh'
  let P : α → K := fun i => (Q j₀)⁻¹ * R i
  have hP (i : α) : P i ≠ 0 := mul_ne_zero (inv_ne_zero (hQ j₀)) (hR i)
  have hPt (i : α) : P i * t i = u i := by
    change ((Q j₀)⁻¹ * R i) * t i = u i
    calc
      ((Q j₀)⁻¹ * R i) * t i = (Q j₀)⁻¹ * (R i * t i) := by ring
      _ = (Q j₀)⁻¹ * (Q j₀ * u i) := by rw [hRt i]
      _ = u i := by simp [hQ j₀]
  refine ⟨P, hP, hPt, ?_⟩
  intro i j
  apply rescale (E i j) (P i * E j i) (P j) (hP j)
  change E i j * ((Q j₀)⁻¹ * R j) = ((Q j₀)⁻¹ * R i) * E j i
  calc
    E i j * ((Q j₀)⁻¹ * R j) = (Q j₀)⁻¹ * (E i j * R j) := by ring
    _ = (Q j₀)⁻¹ * (R i * E j i) := by
      rw [unscale (E i j) (R i * E j i) (R j) (hR j) (hE i j)]
    _ = ((Q j₀)⁻¹ * R i) * E j i := by ring

/-- The exact block criterion. The fixed rank-one factors on the two
cross-blocks allow the necessity direction to be proved by taking one
nonzero coordinate of `u` or `s`; this argument in fact does not require
irreducibility of the whole matrix. -/
theorem diagonal_equivalence_iff_conditions
    (E : Matrix α α K) (F : Matrix β β K)
    (u t : α → K) (v s : β → K)
    (hu : ∃ i, u i ≠ 0) (hs : ∃ j, s j ≠ 0) :
    DiagonallyEquivalent (original E F u t v s)
      (cutTranspose E F u t v s) ↔
    (∃ Q : β → K, (∀ j, Q j ≠ 0) ∧
      (∀ j, Q j * s j = v j) ∧
      (∀ i j, F j i = Q i * F i j * (Q j)⁻¹)) ∨
    (∃ P : α → K, (∀ i, P i ≠ 0) ∧
      (∀ i, P i * t i = u i) ∧
      (∀ i j, E i j = P i * E j i * (P j)⁻¹)) := by
  constructor
  · intro h
    rcases h with h | h
    · exact Or.inl (right_condition_of_similar E F u t v s hu h)
    · exact Or.inr (left_condition_of_transpose_similar E F u t v s hs h)
  · rintro (⟨Q, hQ, hQs, hF⟩ | ⟨P, hP, hPt, hE⟩)
    · exact Or.inl (similar_of_right_condition E F u t v s Q hQ hQs hF)
    · exact Or.inr (similar_transpose_of_left_condition E F u t P v s hP hPt hE)

/-- The conventional graph-theoretic definition of irreducibility:
every nonempty proper set has a nonzero outgoing matrix entry. -/
def IsIrreducible {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι K) : Prop :=
  ∀ S : Finset ι, S.Nonempty → S ≠ Finset.univ →
    ∃ i ∈ S, ∃ j ∉ S, A i j ≠ 0

/-- **Diagonal Equivalence of a Cut-Transpose** (Shaoda Ji).
The local block criterion is valid in particular for irreducible
matrices of size at least four and cuts with both blocks of size at
least two. In fact the argument above proves a stronger statement:
given the displayed rank-one factorization, irreducibility and the
block-size bounds are not needed for the equivalence itself.
-/
theorem diagonal_equivalence_of_cut_transpose
    [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    (E : Matrix α α K) (F : Matrix β β K)
    (u t : α → K) (v s : β → K)
    (hu : ∃ i, u i ≠ 0) (hs : ∃ j, s j ≠ 0)
    (_hirr : IsIrreducible (original E F u t v s)) :
    DiagonallyEquivalent (original E F u t v s)
      (cutTranspose E F u t v s) ↔
    (∃ Q : β → K, (∀ j, Q j ≠ 0) ∧
      (∀ j, Q j * s j = v j) ∧
      (∀ i j, F j i = Q i * F i j * (Q j)⁻¹)) ∨
    (∃ P : α → K, (∀ i, P i ≠ 0) ∧
      (∀ i, P i * t i = u i) ∧
      (∀ i j, E i j = P i * E j i * (P j)⁻¹)) := by
  exact diagonal_equivalence_iff_conditions E F u t v s hu hs

end
end DetPoly.CutTranspose
