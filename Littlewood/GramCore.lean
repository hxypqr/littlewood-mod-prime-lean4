import Mathlib

/-! # Principal minors and integer Gram determinants

The lower bound is obtained from principal minors indexed by subsets of a row
basis. An independent collection of integer rows has a nonzero integer Gram
determinant, which is positive by real positive semidefiniteness.
-/

namespace Littlewood.Gram
open Matrix Finset
open scoped Matrix

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]

/-- Expand the determinant using multilinearity in the rows. -/
lemma det_expand (A : Matrix ι ι ℝ) (t : ℝ) :
    (1 + t • A).det = ∑ S : Finset ι, t ^ S.card *
        (A.submatrix (Subtype.val : S → ι) (Subtype.val : S → ι)).det := by
  rw [add_comm]
  change detRowAlternating ((t • A).row + (1 : Matrix ι ι ℝ).row) = _
  rw [AlternatingMap.map_add_univ]
  refine sum_congr rfl fun S _ => ?_
  change (Matrix.of (S.piecewise (t • A).row (1 : Matrix ι ι ℝ).row)).det = _
  rw [det_piecewise_one_eq_submatrix_det]
  change (t • A.submatrix (Subtype.val : S → ι) (Subtype.val : S → ι)).det = _
  rw [det_smul, Fintype.card_coe]

omit [DecidableEq ι] in
lemma gram_psd (A : Matrix ι κ ℝ) : (A * Aᵀ).PosSemidef := by
  simpa only [conjTranspose_eq_transpose_of_trivial] using posSemidef_self_mul_conjTranspose A

omit [DecidableEq ι] in
/-- Extract a set of row indices spanning a basis over the rationals. -/
lemma row_basis (A : Matrix ι κ ℚ) :
    ∃ S : Finset ι, S.card = A.rank ∧ LinearIndepOn ℚ A.row (↑S) := by
  classical
  obtain ⟨τ, a, ha, hspan, hli⟩ := exists_linearIndependent' ℚ A.row
  letI : Fintype τ := Fintype.ofInjective a ha
  refine ⟨univ.map ⟨a, ha⟩, ?_, ?_⟩
  · rw [card_map, card_univ, A.rank_eq_finrank_span_row, ← hspan]
    exact linearIndependent_iff_card_eq_finrank_span.mp hli
  · have h : (↑(univ.map ⟨a, ha⟩) : Set ι) = Set.range a := by
      ext i
      simp [Set.mem_range]
    rw [h]
    exact (linearIndepOn_range_iff ha A.row).2 hli

lemma cast_gram_det (A : Matrix ι κ ℤ) (K : Type*) [CommRing K] :
    ((A * Aᵀ).det : K) =
      ((A.map (Int.cast : ℤ → K)) * (A.map (Int.cast : ℤ → K))ᵀ).det := by
  change Int.castRingHom K (A * Aᵀ).det = _
  rw [RingHom.map_det]
  change ((A * Aᵀ).map (Int.castRingHom K)).det = _
  rw [Matrix.map_mul]
  rfl

lemma gram_det_ge_one (A : Matrix ι κ ℤ)
    (hli : LinearIndependent ℚ (A.map (Int.cast : ℤ → ℚ)).row) :
    1 ≤ ((A.map (Int.cast : ℤ → ℝ)) * (A.map (Int.cast : ℤ → ℝ))ᵀ).det := by
  let B := A.map (Int.cast : ℤ → ℚ)
  have hr : (B * Bᵀ).rank = Fintype.card ι := by
    rw [rank_self_mul_transpose]
    exact hli.rank_matrix
  have hi : LinearIndependent ℚ (B * Bᵀ).row := by
    rw [linearIndependent_iff_card_eq_finrank_span, Set.finrank,
      ← Matrix.rank_eq_finrank_span_row]
    exact hr.symm
  have hne : (A * Aᵀ).det ≠ 0 := by
    have hh : ((A * Aᵀ).det : ℚ) ≠ 0 := by
      rw [cast_gram_det]
      exact ((isUnit_iff_isUnit_det _).mp (linearIndependent_rows_iff_isUnit.mp hi)).ne_zero
    exact fun h => hh (by rw [h, Int.cast_zero])
  have hnn : 0 ≤ (A * Aᵀ).det := by
    have hh : 0 ≤ ((A * Aᵀ).det : ℝ) := by
      rw [cast_gram_det]
      exact (gram_psd _).det_nonneg
    exact_mod_cast hh
  rw [← cast_gram_det]
  exact_mod_cast (show (1 : ℤ) ≤ (A * Aᵀ).det by omega)

/-- Each subset of an independent set of integer rows contributes at least
its scalar weight in the principal minor expansion. -/
lemma rank_lower (A : Matrix ι κ ℤ) :
    (5 : ℝ) ^ (A.map (Int.cast : ℤ → ℚ)).rank ≤
      (1 + (4 : ℝ) • ((A.map (Int.cast : ℤ → ℝ)) *
        (A.map (Int.cast : ℤ → ℝ))ᵀ)).det := by
  obtain ⟨S, hs, hi⟩ := row_basis (A.map (Int.cast : ℤ → ℚ))
  let B := A.map (Int.cast : ℤ → ℝ)
  rw [det_expand, ← hs]
  calc
    (5 : ℝ) ^ S.card = ∑ T ∈ S.powerset, (4 : ℝ) ^ T.card := by
      simpa [show (4:ℝ) + 1 = 5 by norm_num] using (Finset.prod_add_one (f := fun _ : ι => (4 : ℝ)) S)
    _ ≤ ∑ T ∈ S.powerset, (4 : ℝ) ^ T.card *
        ((B * Bᵀ).submatrix (Subtype.val : T → ι) (Subtype.val : T → ι)).det := by
      refine sum_le_sum fun T ht => le_mul_of_one_le_right (by positivity) ?_
      rw [Matrix.submatrix_mul B Bᵀ _ id _ Function.bijective_id]
      exact gram_det_ge_one (A.submatrix (Subtype.val : T → ι) id) (hi.mono (mem_powerset.mp ht))
    _ ≤ _ := by
      refine sum_le_univ_sum_of_nonneg fun T => mul_nonneg (by positivity) ?_
      exact ((gram_psd B).submatrix _).det_nonneg

end Littlewood.Gram
