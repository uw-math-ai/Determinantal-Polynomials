/-
Copyright (c) 2026 University of Washington Math AI Lab. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import DetPoly.CGGR.PairCut

/-!
# CGGR Section 3: the induction (step 3)

`Matrix.cggr_core` is CGGR Theorem 1.1 for matrices with nonzero off-diagonal entries, assuming
`LoewyNoCut` and `BaseCaseFour`. This is the paper's own contribution. The proof is by strong
induction on `card n` (`cggr_core_step`):

1. No cut: Lemma 2.8 (`diagEquivalent_of_forall_not_hasCut`), with the empty sequence.
2. Otherwise take a minimal cut `S` of `A` (`exists_isMinimalCut`). By CGGR Lemmas 3.5 and 3.6
   (`IsMinimalCut.exists_hasCut_cutTranspose`, in `CGGR.PairCut`), `S` is a cut of `B` or of
   `ct_X(B)` for a cut `X` of `B`. In the second case work with `B' = ct_X(B)` and append `X` at the
   end (`ct_X(ct_X(B)) = B`, `IsCutFactorization.cutTranspose_cutTranspose`).
3. Apply the induction hypothesis to `A[S̄ + s]` and `B'[S̄ + s]`, of size `n - |S| + 1 < n`, and
   lift the sequence to `A` (CGGR Claim 3.8, `CutSeq.lift`). Along the lift `S` stays a minimal cut.
4. CGGR Lemma 3.9 (`diagEquivalent_or_cutTranspose_of_principalSubmatrix`) adds at most one
   cut-transpose, at `S`.

The bound: the induction gives fewer than `2(n - |S| + 1) ≤ 2n - 2` sets, and steps 2 and 4 add
at most two.

Lemma 3.9 is proved by gluing 3-cycle products (`diagSimilar_of_cycles_glue`) rather than with the
`collapseCompl` gluing lemmas below, which are kept as an alternative formulation.

## Gluing with collapsed sides

`diagSimilar_of_collapseCompl` generalizes `Matrix.diagSimilar_transpose_of_collapseCompl` from
`(A, Aᵀ)` to two matrices `A`, `B` sharing a cut: diagonal similarities of the two collapsed sides
glue to one between `B` and `A`. The `Xᶜ`-side of `ct_X(A)` is the transpose of the `Xᶜ`-side of
`A`, which gives `diagSimilar_cutTranspose_of_collapseCompl`.
-/

@[expose] public section

namespace Matrix

section Gluing

variable {𝕂 n : Type*} [Fintype n] [DecidableEq n] [Field 𝕂]
  {A B : Matrix n n 𝕂} {X : Finset n} {p q u v p' q' u' v' : n → 𝕂}

omit [Fintype n] in
/-- Cut-transposing at `X` does not change the `X`-side. -/
theorem collapseCompl_cutTranspose_self (A : Matrix n n 𝕂) (X : Finset n) (p q u v : n → 𝕂) :
    (A.cutTranspose X p q u v).collapseCompl X p v = A.collapseCompl X p v := by
  ext (_ | ⟨i, hi⟩) (_ | ⟨j, hj⟩) <;> simp_all [collapseCompl, cutTranspose]

/-- Cut-transposing at `X` transposes the `Xᶜ`-side. -/
theorem collapseCompl_cutTranspose_compl (A : Matrix n n 𝕂) (X : Finset n) (p q u v : n → 𝕂) :
    (A.cutTranspose X p q u v).collapseCompl Xᶜ q u = (A.collapseCompl Xᶜ u q)ᵀ := by
  ext (_ | ⟨i, hi⟩) (_ | ⟨j, hj⟩) <;> simp [collapseCompl, cutTranspose]
  simp_all

/-- **Gluing** (CGGR Lemma 3.9, Case I). If `A` and `B` share the cut `X` and their collapsed
sides are diagonally similar, then so are `B` and `A`. -/
theorem diagSimilar_of_collapseCompl (hA : A.IsCutFactorization X p q u v)
    (hB : B.IsCutFactorization X p' q' u' v')
    (hX : DiagSimilar (B.collapseCompl X p' v') (A.collapseCompl X p v))
    (hXc : DiagSimilar (B.collapseCompl Xᶜ u' q') (A.collapseCompl Xᶜ u q)) :
    DiagSimilar B A := by
  simp only [diagSimilar_iff_forall_apply, Units.val_inv_eq_inv_val] at hX hXc ⊢
  obtain ⟨d, hd⟩ := hX
  obtain ⟨e, he⟩ := hXc
  -- the collapsed vertices fix how the two scalings are matched up
  have hp : ∀ (i : n) (hi : i ∈ X), p' i = d (some ⟨i, hi⟩) * p i * (d none : 𝕂)⁻¹ :=
    fun i hi ↦ by simpa [collapseCompl] using hd (some ⟨i, hi⟩) none
  have hv : ∀ (i : n) (hi : i ∈ X), v' i = d none * v i * (d (some ⟨i, hi⟩) : 𝕂)⁻¹ :=
    fun i hi ↦ by simpa [collapseCompl] using hd none (some ⟨i, hi⟩)
  have hu : ∀ (j : n) (hj : j ∉ X),
      u' j = e (some ⟨j, Finset.mem_compl.2 hj⟩) * u j * (e none : 𝕂)⁻¹ :=
    fun j hj ↦ by simpa [collapseCompl] using he (some ⟨j, Finset.mem_compl.2 hj⟩) none
  have hq : ∀ (j : n) (hj : j ∉ X),
      q' j = e none * q j * (e (some ⟨j, Finset.mem_compl.2 hj⟩) : 𝕂)⁻¹ :=
    fun j hj ↦ by simpa [collapseCompl] using he none (some ⟨j, Finset.mem_compl.2 hj⟩)
  refine ⟨fun i ↦ if hi : i ∈ X then d (some ⟨i, hi⟩) * e none
    else e (some ⟨i, Finset.mem_compl.2 hi⟩) * d none, fun i j ↦ ?_⟩
  by_cases hi : i ∈ X <;> by_cases hj : j ∈ X <;>
    simp only [hi, hj, dite_true, dite_false, Units.val_mul]
  · have h := hd (some ⟨i, hi⟩) (some ⟨j, hj⟩)
    simp only [collapseCompl] at h
    rw [h]; field_simp
  · rw [hB.1 i hi j hj, hA.1 i hi j hj, hp i hi, hq j hj]; field_simp
  · rw [hB.2 j hj i hi, hA.2 j hj i hi, hu i hi, hv j hj]; field_simp
  · have h := he (some ⟨i, Finset.mem_compl.2 hi⟩) (some ⟨j, Finset.mem_compl.2 hj⟩)
    simp only [collapseCompl] at h
    rw [h]; field_simp

/-- **Gluing, transposed side** (CGGR Lemma 3.9, Case II). If the `X`-sides of `B` and `A` are
diagonally similar, and the `Xᶜ`-side of `B` is diagonally similar to the transpose of that of
`A`, then `B` is diagonally similar to `ct_X(A)`. -/
theorem diagSimilar_cutTranspose_of_collapseCompl (hB : B.IsCutFactorization X p' q' u' v')
    (hX : DiagSimilar (B.collapseCompl X p' v') (A.collapseCompl X p v))
    (hXc : DiagSimilar (B.collapseCompl Xᶜ u' q') (A.collapseCompl Xᶜ u q)ᵀ) :
    DiagSimilar B (A.cutTranspose X p q u v) := by
  refine diagSimilar_of_collapseCompl (isCutFactorization_cutTranspose A X p q u v) hB ?_ ?_
  · rwa [collapseCompl_cutTranspose_self]
  · rwa [collapseCompl_cutTranspose_compl]

end Gluing

/-! ### CGGR Lemma 3.9 -/

section Lemma39

variable {𝕂 n : Type*} [Fintype n] [DecidableEq n] [Field 𝕂] {A B : Matrix n n 𝕂}

/-- **Gluing by 3-cycles** (CGGR Lemma 3.9, Case I). Let `A` and `B` share the cut `S`, with
`s ∈ S` and `t ∉ S`. If their 3-cycle products through `s` agree inside `S + t` and inside
`S̄ + s`, then `A ~DS B`. Every other 3-cycle through `s` crosses the cut, and the rank-one cross
blocks rewrite it through `t` as a product of a cycle inside `S + t` and 2-cycles. -/
theorem diagSimilar_of_cycles_glue (hA : A.OffDiagNeZero) (h : A.PrincipalMinorEquivalent B)
    {S : Finset n} (hSA : A.HasCut S) (hSB : B.HasCut S) {s t : n} (hs : s ∈ S) (ht : t ∉ S)
    (h₁ : ∀ i ∈ insert t S, ∀ j ∈ insert t S,
      A s i * A i j * A j s = B s i * B i j * B j s)
    (h₂ : ∀ i ∈ insert s Sᶜ, ∀ j ∈ insert s Sᶜ,
      A s i * A i j * A j s = B s i * B i j * B j s) :
    DiagSimilar A B := by
  have hst : s ≠ t := fun e ↦ ht (e ▸ hs)
  rw [hA.diagSimilar_iff s]
  refine ⟨h.diag_eq, h.mul_eq, fun i j ↦ ?_⟩
  have hcA := hasCut_iff_rankOneOn.1 hSA
  have hcB := hasCut_iff_rankOneOn.1 hSB
  have htS : t ∈ Sᶜ := Finset.mem_compl.2 ht
  by_cases hi : i ∈ S <;> by_cases hj : j ∈ S
  · exact h₁ i (Finset.mem_insert_of_mem hi) j (Finset.mem_insert_of_mem hj)
  · have hj' : j ∈ Sᶜ := Finset.mem_compl.2 hj
    have eA : A i j * A s t = A i t * A s j := hcA.2.2.1 i hi s hs j hj' t htS
    have eB : B i j * B s t = B i t * B s j := hcB.2.2.1 i hi s hs j hj' t htS
    have c₁ := h₁ i (Finset.mem_insert_of_mem hi) t (Finset.mem_insert_self t S)
    apply mul_right_cancel₀ (mul_ne_zero (hA s t hst) (hA t s hst.symm))
    linear_combination (A s i * A j s * A t s) * eA + (A s j * A j s) * c₁ +
      (B s i * B i t * B t s) * h.mul_eq s j - (B s i * B j s * B t s) * eB -
      (B s i * B i j * B j s) * h.mul_eq s t
  · have hi' : i ∈ Sᶜ := Finset.mem_compl.2 hi
    have eA : A i j * A t s = A i s * A t j := by
      have := hcA.2.2.2 j hj s hs i hi' t htS
      simp only [transpose_apply] at this
      linear_combination this
    have eB : B i j * B t s = B i s * B t j := by
      have := hcB.2.2.2 j hj s hs i hi' t htS
      simp only [transpose_apply] at this
      linear_combination this
    have c₁ := h₁ t (Finset.mem_insert_self t S) j (Finset.mem_insert_of_mem hj)
    apply mul_right_cancel₀ (mul_ne_zero (hA t s hst.symm) (hA s t hst))
    linear_combination (A s i * A j s * A s t) * eA + (A s i * A i s) * c₁ +
      (B s t * B t j * B j s) * h.mul_eq s i - (B s i * B j s * B s t) * eB -
      (B s i * B i j * B j s) * h.mul_eq t s
  · exact h₂ i (Finset.mem_insert_of_mem (Finset.mem_compl.2 hi)) j
      (Finset.mem_insert_of_mem (Finset.mem_compl.2 hj))

/-- **Gluing two sides of a common cut** (the core of CGGR Lemma 3.9). Let `S` be a cut of `A` and
of `B`, with `s ∈ S` and `t ∉ S`. If `A[S + t] ~DE B[S + t]` and `A[S̄ + s] ~DE B[S̄ + s]`, then
`A ~DE B` or `ct_S(A) ~DE B`.

The 3-cycles of `ct_S(A)` through `s` are those of `A` inside `S + t` and those of `Aᵀ` inside
`S̄ + s` (`cycle_cutTranspose_left`/`_right`), so each of the four combinations of
straight/transposed sides is a case of `diagSimilar_of_cycles_glue`. -/
theorem diagEquivalent_or_cutTranspose_of_diagEquivalent (hA : A.OffDiagNeZero)
    (h : A.PrincipalMinorEquivalent B) {S : Finset n} (hSA : A.HasCut S) (hSB : B.HasCut S)
    {s t : n} (hs : s ∈ S) (ht : t ∉ S)
    (hU : DiagEquivalent (A.principalSubmatrix (insert t S)) (B.principalSubmatrix (insert t S)))
    (hT : DiagEquivalent (A.principalSubmatrix (insert s Sᶜ)) (B.principalSubmatrix (insert s Sᶜ)))
    {p q u v : n → 𝕂} (hf : A.IsCutFactorization S p q u v) :
    DiagEquivalent A B ∨ DiagEquivalent (A.cutTranspose S p q u v) B := by
  have hsU : s ∈ insert t S := Finset.mem_insert_of_mem hs
  have hsT : s ∈ insert s Sᶜ := Finset.mem_insert_self s _
  set C := A.cutTranspose S p q u v with hCdef
  have hC : C.OffDiagNeZero := hA.cutTranspose hf
  have hCB : C.PrincipalMinorEquivalent B := (principalMinorEquivalent_cutTranspose hf).symm.trans h
  have hCS : C.HasCut S := (isCutFactorization_cutTranspose A S p q u v).hasCut hSA.1 hSA.2.1
  have hCl : ∀ i ∈ insert t S, ∀ j ∈ insert t S,
      C s i * C i j * C j s = A s i * A i j * A j s := by
    intro i hi j hj
    refine cycle_cutTranspose_left hf hs ?_
    rw [Finset.mem_insert] at hi hj
    rcases hi with rfl | hi
    · rcases hj with rfl | hj
      · exact .inr (.inr rfl)
      · exact .inr (.inl hj)
    · exact .inl hi
  have hCr : ∀ i ∈ insert s Sᶜ, ∀ j ∈ insert s Sᶜ,
      C s i * C i j * C j s = Aᵀ s i * Aᵀ i j * Aᵀ j s := fun i hi j hj ↦
    cycle_cutTranspose_right hf hs (by simpa using hi) (by simpa using hj)
  rcases hU.cycle_eq hsU with hU | hU <;> rcases hT.cycle_eq hsT with hT | hT
  · exact .inl (.inl (diagSimilar_of_cycles_glue hA h hSA hSB hs ht hU hT))
  · refine .inr (.inl (diagSimilar_of_cycles_glue hC hCB hCS hSB hs ht
      (fun i hi j hj ↦ (hCl i hi j hj).trans (hU i hi j hj)) fun i hi j hj ↦ ?_))
    rw [hCr i hi j hj]
    have := hT j hj i hi
    simp only [transpose_apply] at this ⊢
    linear_combination this
  · refine .inr (.inr (diagSimilar_of_cycles_glue hC hCB.transpose_right hCS
      (hasCut_transpose_iff.2 hSB) hs ht
      (fun i hi j hj ↦ (hCl i hi j hj).trans (hU i hi j hj)) fun i hi j hj ↦ ?_))
    rw [hCr i hi j hj]
    have := hT j hj i hi
    simp only [transpose_apply] at this ⊢
    linear_combination this
  · exact .inl (.inr (diagSimilar_of_cycles_glue hA h.transpose_right hSA
      (hasCut_transpose_iff.2 hSB) hs ht hU hT))

end Lemma39

/-- **CGGR Lemma 3.9.** Let `S` be a minimal cut of `A` and a cut of `B`, and let `s ∈ S` with
`A[S̄ + s] ~DE B[S̄ + s]`. Then `A ~DE B` or `ct_S(A) ~DE B`.

For `t ∉ S`, `A[S + t]` has no cut (CGGR Lemma 3.3), so `A[S + t] ~DE B[S + t]` (Lemma 2.8), and
`diagEquivalent_or_cutTranspose_of_diagEquivalent` glues the two sides. The conference version
states the conclusion with `~DS`; the case where the `S`-side is transposed gives
`ct_S(A) ~DS Bᵀ`, so the conclusion is `~DE`. -/
theorem diagEquivalent_or_cutTranspose_of_principalSubmatrix.{u, v} (hL : LoewyNoCut.{u, v})
    {𝕂 : Type v} [Field 𝕂] {n : Type u} [Fintype n] [DecidableEq n] {A B : Matrix n n 𝕂}
    (hA : A.OffDiagNeZero) (h : A.PrincipalMinorEquivalent B) {S : Finset n}
    (hS : A.IsMinimalCut S) (hSB : B.HasCut S) {s : n} (hs : s ∈ S)
    (hT : DiagEquivalent (A.principalSubmatrix (insert s Sᶜ)) (B.principalSubmatrix (insert s Sᶜ)))
    {p q u v : n → 𝕂} (hf : A.IsCutFactorization S p q u v) :
    DiagEquivalent A B ∨ DiagEquivalent (A.cutTranspose S p q u v) B := by
  obtain ⟨t, ht⟩ := hS.1.compl_nonempty
  rw [Finset.mem_compl] at ht
  exact diagEquivalent_or_cutTranspose_of_diagEquivalent hA h hS.1 hSB hs ht
    (diagEquivalent_principalSubmatrix_of_not_hasCutIn hL hA h (hS.not_hasCutIn_insert hA ht))
    hT hf

/-! ### Claim 3.8: lifting cut sequences from `A[S̄ + s]` -/

section Lift

variable {𝕂 n : Type*} [Fintype n] [DecidableEq n] [Field 𝕂] {A B C : Matrix n n 𝕂}

/-- Appending one cut-transpose to a cut sequence. -/
theorem CutSeq.append_single {Xs : List (Finset n)} {X : Finset n} (h : CutSeq A Xs B)
    (hstep : B.IsCutTransposeAt X C) : CutSeq A (Xs ++ [X]) C := by
  induction h with
  | nil => exact .cons hstep (.nil _)
  | cons h₁ _ ih => exact .cons h₁ (ih hstep)

/-- Claim 3.8's lift of a subset `Y` of `S̄ + s` to `n`: add `S` when `s ∈ Y`. -/
def liftCut (S : Finset n) (s : n) (Y : Finset (insert s Sᶜ : Finset n)) : Finset n :=
  if (⟨s, Finset.mem_insert_self s Sᶜ⟩ : (insert s Sᶜ : Finset n)) ∈ Y then
    S ∪ Y.map (Function.Embedding.subtype _)
  else Y.map (Function.Embedding.subtype _)

variable {S : Finset n} {s : n}

/-- The lift restricts back to `Y` (Observation 3.7: the cut-transpose at `liftCut S s Y`
restricts to the cut-transpose of `A[S̄ + s]` at `Y`). -/
theorem liftCut_subtype (hs : s ∈ S) (Y : Finset (insert s Sᶜ : Finset n)) :
    (liftCut S s Y).subtype (· ∈ insert s Sᶜ) = Y := by
  ext ⟨x, hx⟩
  simp only [Finset.mem_subtype, liftCut]
  split_ifs with hsY
  · simp only [Finset.mem_union, Finset.mem_map, Function.Embedding.coe_subtype]
    constructor
    · rintro (hxS | ⟨⟨y, hy⟩, hyY, rfl⟩)
      · obtain rfl : x = s := by
          rcases Finset.mem_insert.1 hx with h | h
          · exact h
          · exact absurd hxS (Finset.mem_compl.1 h)
        exact hsY
      · exact hyY
    · exact fun h ↦ .inr ⟨⟨x, hx⟩, h, rfl⟩
  · simp only [Finset.mem_map, Function.Embedding.coe_subtype]
    constructor
    · rintro ⟨⟨y, hy⟩, hyY, rfl⟩
      exact hyY
    · exact fun h ↦ ⟨⟨x, hx⟩, h, rfl⟩

/-- The lift is nested with `S`. -/
theorem liftCut_nested (Y : Finset (insert s Sᶜ : Finset n)) :
    S ⊆ liftCut S s Y ∨ S ⊆ (liftCut S s Y)ᶜ := by
  unfold liftCut
  split_ifs with hsY
  · exact .inl Finset.subset_union_left
  · refine .inr fun x hxS ↦ Finset.mem_compl.2 fun hx ↦ ?_
    obtain ⟨⟨y, hy⟩, hyY, rfl⟩ := Finset.mem_map.1 hx
    rcases Finset.mem_insert.1 hy with rfl | hy'
    · exact hsY hyY
    · exact Finset.mem_compl.1 hy' hxS

/-- The lift of a cut of `A[S̄ + s]` is a cut of `A` (CGGR Lemma 3.4, for the cut `S̄`). -/
theorem hasCut_liftCut (hA : A.OffDiagNeZero) (hS : A.HasCut S) (hs : s ∈ S)
    {Y : Finset (insert s Sᶜ : Finset n)} (hY : (A.principalSubmatrix (insert s Sᶜ)).HasCut Y) :
    A.HasCut (liftCut S s Y) := by
  rw [hasCut_principalSubmatrix_iff] at hY
  set Y' := Y.map (Function.Embedding.subtype (· ∈ insert s Sᶜ)) with hY'
  have hsSc : s ∉ Sᶜ := by simpa using hs
  have hmemY' : ∀ x, x ∈ Y' ↔ ∃ h : x ∈ insert s Sᶜ, ⟨x, h⟩ ∈ Y := fun x ↦ by simp [hY']
  unfold liftCut
  split_ifs with hsY
  · -- the complement of `Y'` in `S̄ + s` avoids `s`
    have hsY' : s ∈ Y' := (hmemY' s).2 ⟨_, hsY⟩
    have hZsub : insert s Sᶜ \ Y' ⊆ Sᶜ := fun x hx ↦ by
      obtain ⟨hx₁, hx₂⟩ := Finset.mem_sdiff.1 hx
      rcases Finset.mem_insert.1 hx₁ with rfl | hx₁
      · exact absurd hsY' hx₂
      · exact hx₁
    have := (hasCut_of_hasCutIn_insert hA hS.compl hsSc hZsub hY.compl).compl
    convert this using 1
    ext x
    simp only [Finset.mem_union, Finset.mem_compl, Finset.mem_sdiff, Finset.mem_insert, not_and,
      not_not]
    constructor
    · rintro (hx | hx) h
      · rcases h with rfl | h
        · exact hsY'
        · exact absurd hx h
      · exact hx
    · intro h
      by_cases hx : x ∈ S
      · exact .inl hx
      · exact .inr (h (.inr hx))
  · have hY'sub : Y' ⊆ Sᶜ := fun x hx ↦ by
      obtain ⟨hx₁, hx₂⟩ := (hmemY' x).1 hx
      rcases Finset.mem_insert.1 hx₁ with rfl | hx₁
      · exact absurd hx₂ hsY
      · exact hx₁
    exact hasCut_of_hasCutIn_insert hA hS.compl hsSc hY'sub hY

/-- **CGGR Claim 3.8.** Let `S` be a minimal cut of `A` and `s ∈ S`. A cut sequence `Ys` from a
matrix diagonally similar to `A[S̄ + s]` lifts, set by set through `liftCut`, to a cut sequence
from `A`. Along it `S` stays a minimal cut, and the end restricts to a matrix diagonally similar
to the end of `Ys`. -/
theorem CutSeq.lift (hs : s ∈ S) :
    ∀ (Ys : List (Finset (insert s Sᶜ : Finset n))) {A : Matrix n n 𝕂}
      {A₀ C₀ : Matrix (insert s Sᶜ : Finset n) (insert s Sᶜ : Finset n) 𝕂},
      A.OffDiagNeZero → A.IsMinimalCut S → DiagSimilar A₀ (A.principalSubmatrix (insert s Sᶜ)) →
      CutSeq A₀ Ys C₀ →
      ∃ A', CutSeq A (Ys.map (liftCut S s)) A' ∧ A'.OffDiagNeZero ∧ A'.IsMinimalCut S ∧
        DiagSimilar C₀ (A'.principalSubmatrix (insert s Sᶜ)) := by
  intro Ys
  induction Ys with
  | nil =>
    rintro A A₀ C₀ hA hS hd ⟨⟩
    exact ⟨A, .nil A, hA, hS, hd⟩
  | cons Y Ys ih =>
    rintro A A₀ C₀ hA hS hd (_ | ⟨⟨hY₀, p', q', u', v', hf', rfl⟩, hrest⟩)
    have hYT : (A.principalSubmatrix (insert s Sᶜ)).HasCut Y := hd.hasCut_iff.1 hY₀
    have hX := hasCut_liftCut hA hS.1 hs hYT
    obtain ⟨p, q, u, v, hf⟩ := hX.exists_isCutFactorization
    have hsub := principalSubmatrix_cutTranspose A (liftCut S s Y) (insert s Sᶜ) p q u v
    rw [liftCut_subtype hs] at hsub
    have hfT := hf.principalSubmatrix (insert s Sᶜ)
    rw [liftCut_subtype hs] at hfT
    have hct : DiagSimilar (A₀.cutTranspose Y p' q' u' v')
        ((A.cutTranspose (liftCut S s Y) p q u v).principalSubmatrix (insert s Sᶜ)) := by
      rw [hsub]
      exact hd.cutTranspose (hA.principalSubmatrix _).isIrred hY₀.nonempty hY₀.compl_nonempty
        hf' hfT
    obtain ⟨A', hA', hA'off, hA'S, hA'd⟩ := ih (hA.cutTranspose hf)
      (hS.cutTranspose hA hX hf (liftCut_nested Y)) hct hrest
    exact ⟨A', .cons ⟨hX, p, q, u, v, hf, rfl⟩ hA', hA'off, hA'S, hA'd⟩

end Lift

/-! ### The induction -/

/-- The induction step of CGGR Section 3, for a matrix with a cut (or none). -/
theorem cggr_core_step.{u, v} (hL : LoewyNoCut.{u, v}) (h4 : BaseCaseFour.{u, v})
    {𝕂 : Type v} [Field 𝕂] {n : Type u} [Fintype n] [DecidableEq n] [Nonempty n]
    (IH : ∀ (m : Type u) [Fintype m] [DecidableEq m] [Nonempty m],
      Fintype.card m < Fintype.card n → ∀ A B : Matrix m m 𝕂, A.OffDiagNeZero →
        A.PrincipalMinorEquivalent B → A.CutTransposeEquivalentWithin (2 * Fintype.card m) B)
    {A B : Matrix n n 𝕂} (hA : A.OffDiagNeZero) (h : A.PrincipalMinorEquivalent B) :
    A.CutTransposeEquivalentWithin (2 * Fintype.card n) B := by
  have hn : 0 < Fintype.card n := Fintype.card_pos
  by_cases hcut : ∃ X, A.HasCut X
  swap
  · -- no cut: Lemma 2.8
    simp only [not_exists] at hcut
    exact ⟨[], by simpa using hn, A, .nil A,
      diagEquivalent_of_forall_not_hasCut hL hA.isIrred hcut h⟩
  obtain ⟨S, hS⟩ := exists_isMinimalCut hcut
  have hB := hA.of_principalMinorEquivalent h
  -- Step 1 (Lemmas 3.5, 3.6): pass to a matrix `B'` with the cut `S`, at the cost of at most one
  -- cut-transpose at the end
  obtain ⟨B', e, hB'pme, hB'S, he, hfix⟩ : ∃ (B' : Matrix n n 𝕂) (e : List (Finset n)),
      A.PrincipalMinorEquivalent B' ∧ B'.HasCut S ∧ e.length ≤ 1 ∧
        ∀ (Z : Matrix n n 𝕂) (Xs : List (Finset n)), CutSeq A Xs Z → DiagEquivalent Z B' →
          A.CutTransposeEquivalentVia (Xs ++ e) B := by
    rcases hS.exists_hasCut_cutTranspose hL h4 hA h with hBS | ⟨X, p, q, u, v, hX, hf, hXS⟩
    · exact ⟨B, [], h, hBS, by simp, fun Z Xs hZ hd ↦ ⟨Z, by simpa using hZ, hd⟩⟩
    · refine ⟨B.cutTranspose X p q u v, [X], h.trans (principalMinorEquivalent_cutTranspose hf),
        hXS, by simp, fun Z Xs hZ hd ↦ ?_⟩
      have hf' := isCutFactorization_cutTranspose B X p q u v
      have hZX : Z.HasCut X := hd.hasCut_iff.2 (hf'.hasCut hX.1 hX.2.1)
      obtain ⟨p', q', u', v', hfZ⟩ := hZX.exists_isCutFactorization
      have hct := hd.cutTranspose (hB.cutTranspose hf) hX.nonempty hX.compl_nonempty hfZ hf'
      rw [hf.cutTranspose_cutTranspose] at hct
      exact ⟨_, hZ.append_single ⟨hZX, p', q', u', v', hfZ, rfl⟩, hct⟩
  -- Step 2: the induction hypothesis for `A[S̄ + s]`, of size `n - |S| + 1 < n`
  obtain ⟨s, hs⟩ := hS.1.nonempty
  have hsSc : s ∉ Sᶜ := by simpa using hs
  have hTcard : (insert s Sᶜ).card = Fintype.card n - S.card + 1 := by
    rw [Finset.card_insert_of_notMem hsSc, Finset.card_compl]
  have hS2 := hS.1.1
  have hSle : S.card ≤ Fintype.card n := Finset.card_le_univ S
  have hlt : Fintype.card (insert s Sᶜ : Finset n) < Fintype.card n := by
    rw [Fintype.card_coe]
    omega
  have : Nonempty (insert s Sᶜ : Finset n) := ⟨⟨s, Finset.mem_insert_self s _⟩⟩
  obtain ⟨Ys, hYs, C₀, hC₀, hC₀B⟩ := IH _ hlt (A.principalSubmatrix (insert s Sᶜ))
    (B'.principalSubmatrix (insert s Sᶜ)) (hA.principalSubmatrix _) (hB'pme.principalSubmatrix _)
  rw [Fintype.card_coe] at hYs
  -- Step 3 (Claim 3.8): lift the sequence to `A`
  obtain ⟨A', hA', hA'off, hA'S, hA'd⟩ := CutSeq.lift hs Ys hA hS (DiagSimilar.refl _) hC₀
  have hT : DiagEquivalent (A'.principalSubmatrix (insert s Sᶜ))
      (B'.principalSubmatrix (insert s Sᶜ)) := hA'd.symm.diagEquivalent.trans hC₀B
  have hA'B' : A'.PrincipalMinorEquivalent B' := hA'.principalMinorEquivalent.symm.trans hB'pme
  obtain ⟨p, q, u, v, hf⟩ := hA'S.1.exists_isCutFactorization
  have hlen : (Ys.map (liftCut S s)).length + 2 < 2 * Fintype.card n := by
    rw [List.length_map]
    omega
  -- Step 4 (Lemma 3.9): at most one more cut-transpose, at `S`
  rcases diagEquivalent_or_cutTranspose_of_principalSubmatrix hL hA'off hA'B' hA'S hB'S hs hT hf
    with hd | hd
  · exact ⟨_, by rw [List.length_append]; omega, hfix A' _ hA' hd⟩
  · exact ⟨_, by simp only [List.length_append, List.length_singleton]; omega,
      hfix _ _ (hA'.append_single ⟨hA'S.1, p, q, u, v, hf, rfl⟩) hd⟩

/-- **CGGR Theorem 1.1 for matrices with nonzero off-diagonal entries** (CGGR Section 3),
assuming Loewy's theorem and the base case `n = 4`. The hypothesis on `B` is not needed: it follows
from the one on `A` through the 2-cycles. -/
theorem cggr_core.{u, v} (hL : LoewyNoCut.{u, v}) (h4 : BaseCaseFour.{u, v})
    {𝕂 : Type v} [Field 𝕂] {n : Type u} [Fintype n] [DecidableEq n] [Nonempty n]
    {A B : Matrix n n 𝕂} (hA : A.OffDiagNeZero) (_hB : B.OffDiagNeZero)
    (h : A.PrincipalMinorEquivalent B) :
    A.CutTransposeEquivalentWithin (2 * Fintype.card n) B := by
  suffices H : ∀ (N : ℕ) (m : Type u) [Fintype m] [DecidableEq m] [Nonempty m],
      Fintype.card m = N → ∀ A B : Matrix m m 𝕂, A.OffDiagNeZero →
        A.PrincipalMinorEquivalent B → A.CutTransposeEquivalentWithin (2 * Fintype.card m) B from
    H _ n rfl A B hA h
  intro N
  induction N using Nat.strong_induction_on with
  | _ N ih =>
    intro m _ _ _ hm A B hA h
    exact cggr_core_step hL h4 (fun m' _ _ _ hlt A' B' hA' h' ↦ ih _ (hm ▸ hlt) m' rfl A' B' hA' h')
      hA h

end Matrix
