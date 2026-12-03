/-
Copyright (c) 2026 University of Washington Math AI Lab. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import DetPoly.CGGR.PrincipalMinors

/-!
# Hartfiel–Loewy: the generic adjugate of an irreducible matrix has no zero entries

Hartfiel–Loewy (1984), Theorem 1 (Al Ahmadieh, Lemma 4.2): for irreducible `A`, every entry of
`adj(diag(x) + A)` is a nonzero polynomial. The statement over the generic field is
`Matrix.offDiagNeZero_adjugate_genericCharmatrix` in `CGGR.GenericDiagonal`; this file proves the
ingredients.

## Proof

* `coeff_adjugate_mvCharmatrix`: for `i, j ∈ S`, the coefficient of `∏_{k ∉ S} xₖ` in
  `adj(diag(x) + A)ᵢⱼ` is `adj(A[S])ᵢⱼ`. Replacing row `j` of `diag(x) + A` by `eᵢ` gives
  `A' + diag(x with xⱼ = 0)`, where `A'` is `A` with row `j` replaced by `eᵢ`; expand with
  `det_add_diagonal_eq_sum`.
* `IsIrred.exists_shortest_path`: a shortest path `i = f 0 → f 1 → ⋯ → f m = j` in the digraph
  of `A`. It has no forward shortcuts: `A (f s) (f t) = 0` for `t > s + 1`. The path is built
  backwards from `j` along the distance from `i`, so no paths are spliced.
* `adjugate_apply_zero_last_of_hessenberg`: on `A[path]`, ordered along the path, the matrix is
  zero above the superdiagonal. Deleting the last row and the first column leaves a lower
  triangular matrix whose diagonal is the path, so `adj(A[path])ᵢⱼ = ±∏ A (f s) (f (s + 1)) ≠ 0`.
-/

@[expose] public section

namespace Matrix

variable {R n : Type*} [Fintype n] [DecidableEq n]

section Coeff

variable [CommRing R]

/-- For `i, j ∈ S`, the coefficient of `∏_{k ∉ S} xₖ` in `adj(diag(x) + A)ᵢⱼ` is
`adj(A[S])ᵢⱼ`. -/
theorem coeff_adjugate_mvCharmatrix (A : Matrix n n R) {S : Finset n} {i j : n} (hi : i ∈ S)
    (hj : j ∈ S) :
    (A.mvCharmatrix.adjugate i j).coeff (∑ k ∈ Sᶜ, Finsupp.single k 1) =
      (A.principalSubmatrix S).adjugate ⟨i, hi⟩ ⟨j, hj⟩ := by
  have hrow : A.mvCharmatrix.updateRow j (Pi.single i 1) =
      (A.updateRow j (Pi.single i 1)).map MvPolynomial.C +
        diagonal (Function.update MvPolynomial.X j 0) := by
    ext k l
    rcases eq_or_ne k j with rfl | hkj
    · rcases eq_or_ne k l with rfl | hkl
      · by_cases hki : k = i <;> simp [hki]
      · by_cases hli : l = i
        · subst hli
          simp [hkl]
        · simp [hli, hkl]
    · rcases eq_or_ne k l with rfl | hkl
      · simp [mvCharmatrix, hkj, add_comm]
      · simp [mvCharmatrix, hkj, hkl]
  have hX (T : Finset n) : ∏ k ∈ T, (MvPolynomial.X k : MvPolynomial n R) =
      MvPolynomial.monomial (∑ k ∈ T, Finsupp.single k 1) 1 := by
    rw [MvPolynomial.monomial_sum_index, map_one, one_mul]
    rfl
  have hinj {T U : Finset n} (h : ∑ k ∈ T, Finsupp.single k 1 = ∑ k ∈ U, Finsupp.single k 1) :
      T = U := by
    ext l
    have := DFunLike.congr_fun h l
    simp only [Finsupp.finsetSum_apply, Finsupp.single_apply, Finset.sum_ite_eq'] at this
    split_ifs at this <;> simp_all
  set d : n → MvPolynomial n R := Function.update MvPolynomial.X j 0 with hd
  set N := A.updateRow j (Pi.single i 1) with hN
  have hprod (T : Finset n) : ∏ k ∈ Tᶜ, d k =
      if j ∈ T then MvPolynomial.monomial (∑ k ∈ Tᶜ, Finsupp.single k 1) 1 else 0 := by
    split_ifs with hT
    · rw [← hX]
      exact Finset.prod_congr rfl fun k hk ↦
        Function.update_of_ne (by rintro rfl; exact Finset.mem_compl.1 hk hT) _ _
    · exact Finset.prod_eq_zero (Finset.mem_compl.2 hT) (Function.update_self _ _ _)
  have hdet (T : Finset n) :
      ((N.map (MvPolynomial.C : R →+* MvPolynomial n R)).principalSubmatrix T).det =
        MvPolynomial.C (N.principalSubmatrix T).det := by
    rw [RingHom.map_det]
    rfl
  have hsub : N.principalSubmatrix S =
      (A.principalSubmatrix S).updateRow ⟨j, hj⟩ (Pi.single ⟨i, hi⟩ 1) := by
    ext k l
    by_cases hk : (k : n) = j
    · have hk' : k = ⟨j, hj⟩ := Subtype.ext hk
      subst hk'
      by_cases hl : (l : n) = i
      · have hl' : l = ⟨i, hi⟩ := Subtype.ext hl
        subst hl'
        simp [hN]
      · have hl' : l ≠ ⟨i, hi⟩ := fun h ↦ hl (congrArg Subtype.val h)
        simp [hN, hl, hl']
    · have hk' : k ≠ ⟨j, hj⟩ := fun h ↦ hk (congrArg Subtype.val h)
      simp [hN, updateRow_ne hk, updateRow_ne hk']
  rw [adjugate_apply, hrow, det_add_diagonal_eq_sum, MvPolynomial.coeff_sum,
    Finset.sum_eq_single S]
  · simp only [hprod, hj, hdet, ↓reduceIte, MvPolynomial.coeff_C_mul,
      MvPolynomial.coeff_monomial, mul_one]
    rw [hsub, adjugate_apply]
  · intro T _ hT
    have : ∑ k ∈ Tᶜ, Finsupp.single k 1 ≠ ∑ k ∈ Sᶜ, Finsupp.single k 1 :=
      fun h ↦ hT (compl_injective (hinj h))
    rw [hprod]
    split_ifs <;> simp [hdet, MvPolynomial.coeff_C_mul, MvPolynomial.coeff_monomial, this]
  · simp

/-- The corner entry of the adjugate of a matrix that vanishes above its superdiagonal:
`adj(B)₀ₘ = (-1)^m ∏ₛ B s (s + 1)`. Deleting the last row and the first column of `B` leaves a
lower triangular matrix with diagonal `B s (s + 1)`. -/
theorem adjugate_apply_zero_last_of_hessenberg {m : ℕ} (B : Matrix (Fin (m + 1)) (Fin (m + 1)) R)
    (hB : ∀ s t : Fin (m + 1), (s : ℕ) + 1 < t → B s t = 0) :
    B.adjugate 0 (Fin.last m) = (-1) ^ m * ∏ s : Fin m, B s.castSucc s.succ := by
  rw [adjugate_apply, det_succ_row _ (Fin.last m), Finset.sum_eq_single 0]
  · have hsub : (B.updateRow (Fin.last m) (Pi.single 0 1)).submatrix (Fin.last m).succAbove
        (0 : Fin (m + 1)).succAbove = B.submatrix Fin.castSucc Fin.succ := by
      ext s t
      simp
    rw [hsub, det_of_isLowerTriangular]
    · simp
    · intro s t hst
      apply hB
      simp only [OrderDual.toDual_lt_toDual, Fin.lt_def] at hst
      simp only [Fin.val_castSucc, Fin.val_succ]
      omega
  · intro t _ ht
    simp [ht]
  · simp

end Coeff

section Path

variable [Zero R]

omit [Fintype n] [DecidableEq n] in
/-- A shortest path `i = f 0 → ⋯ → f m = j` in the digraph of an irreducible matrix. It visits
no vertex twice and has no forward shortcuts.

Every vertex is reachable from `i`: the unreachable vertices form a set with no edges into it.
Let `d k` be the length of a shortest walk from `i` to `k`. Each edge `k → l` gives
`d l ≤ d k + 1`, and every `l ≠ i` has a predecessor `k` with `d k = d l - 1`. Walking back from
`j` along predecessors gives `f` with `d (f s) = s`, which forces both properties. -/
theorem IsIrred.exists_shortest_path [Finite n] {A : Matrix n n R} (hA : A.IsIrred) (i j : n) :
    ∃ (m : ℕ) (f : ℕ → n), f 0 = i ∧ f m = j ∧ (∀ s < m, A (f s) (f (s + 1)) ≠ 0) ∧
      (∀ s ≤ m, ∀ t ≤ m, s + 1 < t → A (f s) (f t) = 0) ∧
      ∀ s ≤ m, ∀ t ≤ m, f s = f t → s = t := by
  classical
  -- `W ℓ k`: a walk of length `ℓ` from `i` to `k` along nonzero entries
  let W : ℕ → n → Prop := fun ℓ k ↦
    ∃ f : ℕ → n, f 0 = i ∧ f ℓ = k ∧ ∀ s < ℓ, A (f s) (f (s + 1)) ≠ 0
  have hext {ℓ k l} (hw : W ℓ k) (h : A k l ≠ 0) : W (ℓ + 1) l := by
    obtain ⟨f, h0, hk, hf⟩ := hw
    refine ⟨fun t ↦ if t ≤ ℓ then f t else l, by simp [h0], by simp, fun s hs ↦ ?_⟩
    by_cases hsl : s + 1 ≤ ℓ
    · simpa [hsl, show s ≤ ℓ by omega] using hf s (by omega)
    · obtain rfl : s = ℓ := by omega
      simpa [hk] using h
  have hex (k : n) : ∃ ℓ, W ℓ k := by
    by_contra hk
    refine isReducible_iff_exists_set.2
      ⟨{k | ¬ ∃ ℓ, W ℓ k}, ⟨k, hk⟩, ⟨i, by simpa using ⟨0, fun _ ↦ i, rfl, rfl, by simp⟩⟩,
        fun x hx y hy ↦ ?_⟩ hA
    by_contra h
    obtain ⟨ℓ, hw⟩ := not_not.1 hx
    exact hy ⟨ℓ + 1, hext hw h⟩
  let d : n → ℕ := fun k ↦ Nat.find (hex k)
  have hd (k : n) : W (d k) k := Nat.find_spec (hex k)
  have hle {ℓ k} (hw : W ℓ k) : d k ≤ ℓ := Nat.find_min' _ hw
  have hedge {k l : n} (h : A k l ≠ 0) : d l ≤ d k + 1 := hle (hext (hd k) h)
  have hpred (l : n) (s : ℕ) (hl : d l = s + 1) : ∃ k, d k = s ∧ A k l ≠ 0 := by
    obtain ⟨f, h0, hfl, hf⟩ := hd l
    rw [hl] at hfl hf
    have he : A (f s) l ≠ 0 := hfl ▸ hf s (by omega)
    have h₁ : d (f s) ≤ s := hle ⟨f, h0, rfl, fun t ht ↦ hf t (by omega)⟩
    have h₂ := hedge he
    exact ⟨f s, by omega, he⟩
  have hzero (l : n) (hl : d l = 0) : l = i := by
    obtain ⟨f, h0, hfl, -⟩ := hd l
    rw [hl] at hfl
    exact hfl.symm.trans h0
  have hdi : d i = 0 := Nat.le_zero.1 (hle ⟨fun _ ↦ i, rfl, rfl, by simp⟩)
  have key : ∀ s l, d l = s → ∃ f : ℕ → n, f 0 = i ∧ f s = l ∧
      (∀ t < s, A (f t) (f (t + 1)) ≠ 0) ∧ ∀ t ≤ s, d (f t) = t := by
    intro s
    induction s with
    | zero =>
      intro l hl
      refine ⟨fun _ ↦ i, rfl, (hzero l hl).symm, fun t ht ↦ absurd ht (Nat.not_lt_zero t),
        fun t ht ↦ ?_⟩
      rw [Nat.le_zero.1 ht]
      exact hdi
    | succ s ih =>
      intro l hl
      obtain ⟨k, hk, hkl⟩ := hpred l s hl
      obtain ⟨f, h0, hs, hedges, hdist⟩ := ih k hk
      refine ⟨fun t ↦ if t ≤ s then f t else l, by simp [h0], by simp, fun t ht ↦ ?_,
        fun t ht ↦ ?_⟩
      · by_cases hts : t + 1 ≤ s
        · simp only [hts, show t ≤ s by omega, ↓reduceIte]
          exact hedges t (by omega)
        · obtain rfl : t = s := by omega
          simpa [hs] using hkl
      · by_cases hts : t ≤ s
        · simp only [hts, ↓reduceIte]
          exact hdist t hts
        · obtain rfl : t = s + 1 := by omega
          simpa using hl
  obtain ⟨f, h0, hm, hedges, hdist⟩ := key (d j) j rfl
  refine ⟨d j, f, h0, hm, hedges, fun s hs t ht hst ↦ ?_, fun s hs t ht h ↦ ?_⟩
  · by_contra h
    have := hedge h
    rw [hdist s hs, hdist t ht] at this
    omega
  · rw [← hdist s hs, ← hdist t ht, h]

end Path

omit [Fintype n] in
/-- For irreducible `A` over a domain and any `i`, `j`, some principal submatrix containing `i`
and `j` has a nonzero `(i, j)` adjugate entry: take the vertex set of a shortest path from `i` to
`j`, ordered along the path, and apply `adjugate_apply_zero_last_of_hessenberg`. -/
theorem IsIrred.exists_adjugate_principalSubmatrix_ne_zero [Finite n] [CommRing R] [IsDomain R]
    {A : Matrix n n R} (hA : A.IsIrred) (i j : n) :
    ∃ (S : Finset n) (hi : i ∈ S) (hj : j ∈ S),
      (A.principalSubmatrix S).adjugate ⟨i, hi⟩ ⟨j, hj⟩ ≠ 0 := by
  obtain ⟨m, f, h0, hm, hedges, hshort, hinj⟩ := hA.exists_shortest_path i j
  let g : Fin (m + 1) → n := fun t ↦ f t
  have hg : Function.Injective g := fun s t h ↦
    Fin.ext (hinj s (Nat.lt_succ_iff.1 s.2) t (Nat.lt_succ_iff.1 t.2) h)
  let S := Finset.univ.image g
  have hgS (t : Fin (m + 1)) : g t ∈ S := Finset.mem_image_of_mem g (Finset.mem_univ t)
  have hi : i ∈ S := h0 ▸ hgS 0
  have hj : j ∈ S := by simpa [g, hm] using hgS (Fin.last m)
  refine ⟨S, hi, hj, ?_⟩
  let e : Fin (m + 1) ≃ S := Equiv.ofBijective (fun t ↦ ⟨g t, hgS t⟩)
    ⟨fun s t h ↦ hg (congrArg Subtype.val h), fun ⟨x, hx⟩ ↦ by
      obtain ⟨t, -, rfl⟩ := Finset.mem_image.1 hx
      exact ⟨t, rfl⟩⟩
  have hadj := congrFun₂ (adjugate_submatrix_equiv_self e (A.principalSubmatrix S)) 0
    (Fin.last m)
  have he0 : e 0 = ⟨i, hi⟩ := Subtype.ext h0
  have he (t : Fin (m + 1)) : (e t : n) = f t := rfl
  have hel : e (Fin.last m) = ⟨j, hj⟩ := Subtype.ext ((he _).trans (by simpa using hm))
  rw [submatrix_apply, he0, hel] at hadj
  rw [← hadj, adjugate_apply_zero_last_of_hessenberg]
  · refine mul_ne_zero (pow_ne_zero _ (neg_ne_zero.2 one_ne_zero))
      (Finset.prod_ne_zero_iff.2 fun s _ ↦ ?_)
    change A (e s.castSucc : n) (e s.succ : n) ≠ 0
    rw [he, he]
    simpa using hedges s s.2
  · intro s t hst
    change A (e s : n) (e t : n) = 0
    rw [he, he]
    exact hshort s (Nat.lt_succ_iff.1 s.2) t (Nat.lt_succ_iff.1 t.2) hst

end Matrix
