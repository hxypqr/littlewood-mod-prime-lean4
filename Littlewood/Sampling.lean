import Littlewood.SampleLayers
import Littlewood.Predict

/-! # Telescoping the rank increments

The error count is a sum of mixed rank differences. Sum first along columns
with the row set fixed and then along rows.
-/

noncomputable section
namespace Littlewood
open Finset Layers
open scoped BigOperators Classical

variable {ι : Type} [Fintype ι] [DecidableEq ι] (T : Matrix ι ι ℚ)

private def rVal (R C : Finset ι) : ℝ := rk T R C
private def rowDiff (R C : Finset ι) : ℝ := inc (fun S => rVal T S C) R

private lemma rowDiff_eq (R C : Finset ι) :
    rowDiff T R C = ∑ x, if goodRow T R C x then (0 : ℝ) else 1 := by
  unfold rowDiff inc rVal
  refine sum_congr rfl fun x _ => ?_
  dsimp only
  rw [rk_insert_row, Nat.cast_add, Nat.cast_ite, Nat.cast_zero, Nat.cast_one, add_sub_cancel_left]

private lemma colDiff_eq (R C : Finset ι) :
    inc (rVal T R) C = ∑ y, if goodCol T R C y then (0 : ℝ) else 1 := by
  unfold inc rVal
  refine sum_congr rfl fun y _ => ?_
  rw [rk_insert_col, Nat.cast_add, Nat.cast_ite, Nat.cast_zero, Nat.cast_one, add_sub_cancel_left]

private lemma mixedDiff_eq (R C : Finset ι) :
    inc (rowDiff T R) C =
      ∑ z : ι × ι, if goodRow T R C z.1 ∧ goodCol T R C z.2 ∧
        predM T R C z.1 z.2 ≠ T z.1 z.2 then (1 : ℝ) else 0 := by
  unfold rowDiff inc rVal
  rw [Fintype.sum_prod_type]
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun y _ => ?_
  rw [← sum_sub_distrib]
  refine sum_congr rfl fun x _ => ?_
  have h := congrArg (Nat.cast : ℕ → ℝ) (rk_insert_both T R C x y)
  simp only [Nat.cast_add, Nat.cast_ite, Nat.cast_one, Nat.cast_zero] at h
  linarith only [h]

private lemma rowDiff_nonneg (R C : Finset ι) : 0 ≤ rowDiff T R C := by
  rw [rowDiff_eq]
  exact sum_nonneg fun _ _ => by split <;> norm_num

private lemma colDiff_nonneg (R C : Finset ι) : 0 ≤ inc (rVal T R) C := by
  rw [colDiff_eq]
  exact sum_nonneg fun _ _ => by split <;> norm_num

private lemma mixedDiff_nonneg (R C : Finset ι) : 0 ≤ inc (rowDiff T R) C := by
  rw [mixedDiff_eq]
  exact sum_nonneg fun _ _ => by split <;> norm_num

private lemma level_row_nonneg (k : ℕ) (R : Finset ι) :
    0 ≤ inc (fun S => level k (rVal T S)) R := by
  rw [inc_level]
  exact expect_nonneg fun C _ => rowDiff_nonneg T R C

variable (k : ℕ) (hk : 0 < k) (hkp : k ≤ Fintype.card ι)
include hk hkp

/-- The below-endpoint average rank is bounded by the endpoint mean rank. -/
theorem sample_rank_le :
    sample ι k (fun R C => (rk T R C : ℝ)) ≤ avgRank T k := by
  rw [sample_eq]
  refine le_trans (below_mono k (fun R =>
    below_le (rVal T R) (colDiff_nonneg T R) k hk hkp)) ?_
  exact below_le _ (level_row_nonneg T k) k hk hkp

omit hk in
private lemma row_sample_endpoint :
    below k (fun R => level k (rowDiff T R)) ≤
      ((Fintype.card ι : ℝ) / k) * avgRank T k := by
  have he : (fun R => level k (rowDiff T R)) =
      inc (fun S => level k (rVal T S)) := by
    funext R
    exact (inc_level k (rVal T) R).symm
  rw [he]
  exact below_inc_le _ (fun _ => expect_nonneg fun _ _ => Nat.cast_nonneg _)
    (level_row_nonneg T k) k hkp

/-- The expected number of bad rows is at most n times the mean rank ratio. -/
theorem sample_badRow_le :
    sample ι k (fun R C => ∑ x, if goodRow T R C x then (0 : ℝ) else 1) ≤
      (Fintype.card ι : ℝ) * (avgRank T k / k) := by
  simp_rw [← rowDiff_eq]
  rw [sample_eq]
  refine le_trans (below_mono k (fun R =>
    below_le (rowDiff T R) (mixedDiff_nonneg T R) k hk hkp)) ?_
  exact (row_sample_endpoint T k hkp).trans_eq (by ring)

/-- The same bound for bad columns. -/
theorem sample_badCol_le :
    sample ι k (fun R C => ∑ y, if goodCol T R C y then (0 : ℝ) else 1) ≤
      (Fintype.card ι : ℝ) * (avgRank T k / k) := by
  simp_rw [← colDiff_eq]
  rw [sample_eq]
  refine le_trans (below_mono k (fun R =>
    below_inc_le (rVal T R) (fun _ => Nat.cast_nonneg _)
      (colDiff_nonneg T R) k hkp)) ?_
  rw [below_mul]
  refine le_trans (mul_le_mul_of_nonneg_left
    (below_le _ (level_row_nonneg T k) k hk hkp) (by positivity)) ?_
  change (Fintype.card ι : ℝ) / k * avgRank T k ≤ _
  exact le_of_eq (by ring)

/-- Sum the nonnegative mixed rank increments in both directions. -/
theorem sample_errors_le :
    sample ι k (fun R C => ∑ z : ι × ι, if goodRow T R C z.1 ∧ goodCol T R C z.2 ∧
      predM T R C z.1 z.2 ≠ T z.1 z.2 then (1 : ℝ) else 0) ≤
        (Fintype.card ι : ℝ)^2 * (avgRank T k / k) / k := by
  simp_rw [← mixedDiff_eq]
  rw [sample_eq]
  refine le_trans (below_mono k (fun R =>
    below_inc_le (rowDiff T R) (rowDiff_nonneg T R) (mixedDiff_nonneg T R) k hkp)) ?_
  rw [below_mul]
  exact (mul_le_mul_of_nonneg_left (row_sample_endpoint T k hkp)
    (by positivity : 0 ≤ (Fintype.card ι : ℝ) / k)).trans_eq (by ring)

end Littlewood
