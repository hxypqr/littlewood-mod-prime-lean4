import Littlewood.Ensemble
import Littlewood.Sparse
import Littlewood.FourierRank

/-! A second independent sample bounds disagreement on a matching. -/
noncomputable section
namespace Littlewood
open Finset
open Classical
set_option maxHeartbeats 900000

private lemma amortize {p k j s r : ℝ} (h : j ^ 2 ≤ s * r) (hs : 0 ≤ s) (hr : 0 ≤ r) :
    2*p*k*j ≤ k^2*s + p^2*r := by
  have he : (2*p*k*j)^2 ≤ (k^2*s+p^2*r)^2 := by
    have hc := mul_le_mul_of_nonneg_left h (show 0 ≤ 4*p^2*k^2 by positivity)
    nlinarith only [hc, sq_nonneg (k^2*s-p^2*r)]
  exact le_of_sq_le_sq he (by positivity)

namespace Forecast
variable {ι : Type} [Fintype ι] [DecidableEq ι]

omit [Fintype ι] in
lemma mask_nz (A : Matrix ι ι ℚ) (P : Forecast ι) (z : ι × ι)
    (h : mask (A - P.val) P.rows P.cols z.1 z.2 ≠ 0) :
    z.1 ∈ P.rows ∧ z.2 ∈ P.cols ∧ P.val z.1 z.2 ≠ A z.1 z.2 := by
  simp only [mask, Matrix.of_apply, Matrix.sub_apply] at h
  split at h
  · exact ⟨by tauto, by tauto, (sub_ne_zero.mp h).symm⟩
  · contradiction

lemma compare (A T : Matrix ι ι ℚ) (P Q : Forecast ι) (s : Finset (ι × ι))
    (hrow : Set.InjOn Prod.fst (s : Set (ι × ι))) (hcol : Set.InjOn Prod.snd (s : Set (ι × ι)))
    (hnz : ∀ z ∈ s, mask (A - P.val) P.rows P.cols z.1 z.2 ≠ 0)
    (p k : ℝ) :
    2*p*k * (∑ z ∈ s, Q.miss z (P.val z.1 z.2)) ≤
      k^2 * (P.errors T + Q.errors T) + p^2 * ((P.val.rank : ℝ) + Q.val.rank) := by
  let D := mask (P.val - Q.val) (P.rows ∩ Q.rows) (P.cols ∩ Q.cols)
  let H := s.filter fun z => z.1 ∈ Q.rows ∧ z.2 ∈ Q.cols ∧ Q.val z.1 z.2 ≠ P.val z.1 z.2
  have hH : ∀ z ∈ H, D z.1 z.2 ≠ 0 := by
    intro z hz
    obtain ⟨hzs, hx, hy, he⟩ := mem_filter.mp hz
    obtain ⟨ha,hb,_⟩ := mask_nz A P z (hnz z hzs)
    simp [D, mask, ha,hb,hx,hy, sub_ne_zero.mpr he.symm]
  have hs := matching_sq_le D H (hrow.mono (filter_subset _ _)) (hcol.mono (filter_subset _ _)) hH
  have hr := mask_sub_rank_le P.val Q.val (P.rows ∩ Q.rows) (P.cols ∩ Q.cols)
  let N := (univ.filter fun z : ι × ι => D z.1 z.2 ≠ 0).card
  have hN : (N : ℝ) ≤ P.errors T + Q.errors T := by
    unfold N errors
    rw [← sum_boole, ← sum_add_distrib]
    refine sum_le_sum fun z _ => ?_
    split
    next he =>
      simp only [D, mask, Matrix.of_apply, mem_inter, Matrix.sub_apply] at he
      split at he
      next h =>
        obtain ⟨⟨a,b⟩,c,d⟩ := h
        simp only [miss, a,b,c,d,true_and]
        split_ifs <;> first | norm_num1; done | simp_all [sub_eq_zero]
      next => contradiction
    next => exact add_nonneg (miss_nn _ _ _) (miss_nn _ _ _)
  have e : (∑ z ∈ s, Q.miss z (P.val z.1 z.2)) = (H.card : ℝ) := by
    unfold miss H
    rw [sum_boole]
  rw [e]
  apply amortize _ (le_trans (by positivity : (0:ℝ) ≤ N) hN) (by positivity)
  have hr' : (D.rank : ℝ) ≤ P.val.rank + (Q.val.rank : ℝ) := by exact_mod_cast hr
  have hh : (H.card : ℝ)^2 ≤ N * (D.rank : ℝ) := by exact_mod_cast hs
  exact hh.trans (mul_le_mul hN hr' (by positivity) ((show (0:ℝ) ≤ N by positivity).trans hN))

end Forecast
end Littlewood
