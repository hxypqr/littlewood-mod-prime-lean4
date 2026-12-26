import Mathlib

/-!
A finite partial summation proof of the sharp arctangent bound in Appendix A.
The endpoint primitive replaces integration over the infinite half-line.
-/

noncomputable section
namespace Littlewood
open Real Finset

private def potential (b s : ℝ) : ℝ :=
  4 * b * Real.arctan (2 * b * s) - Real.log (1 + (2 * b * s)^2) / s

/-- Comparison of increments before division by the right endpoint. -/
private lemma atan_increment (b u v : ℝ) (huv : u ≤ v) :
    Real.log (1 + (2*b*v)^2) - Real.log (1 + (2*b*u)^2) ≤
      4*b*v*(Real.arctan (2*b*v) - Real.arctan (2*b*u)) := by
  let F := fun x : ℝ =>
    4*b*v*Real.arctan (2*b*x) - Real.log (1 + (2*b*x)^2)
  let d := fun x : ℝ => 8*b^2*(v-x) / (1+(2*b*x)^2)
  have hd (x : ℝ) : HasDerivAt F (d x) x := by
    have hi : HasDerivAt (fun y => 2*b*y) (2*b) x := by
      simpa using (hasDerivAt_id' x).const_mul (2*b)
    have hp : 1 + (2*b*x)^2 ≠ 0 := by positivity
    have hh := (hi.arctan.const_mul (4*b*v)).sub (((hi.pow 2).const_add 1).log hp)
    apply hh.congr_deriv
    dsimp [d]
    ring
  have hmono : MonotoneOn F (Set.Icc u v) := by
    apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc u v)
      (fun x _ => (hd x).continuousAt.continuousWithinAt)
      (fun x _ => (hd x).hasDerivWithinAt)
    intro x hx
    have h : 0 ≤ v - x := sub_nonneg.mpr (interior_subset hx).2
    dsimp [d]
    positivity
  have h := hmono (Set.left_mem_Icc.mpr huv) (Set.right_mem_Icc.mpr huv) huv
  unfold F at h
  linarith

private lemma potential_nonneg (b s : ℝ) (hs : 0 < s) : 0 ≤ potential b s := by
  have h := atan_increment b 0 s hs.le
  simp only [mul_zero, Real.arctan_zero, sub_zero, zero_pow (by decide : 2 ≠ 0), add_zero,
    Real.log_one] at h
  unfold potential
  rw [sub_nonneg, div_le_iff₀ hs]
  linarith

private lemma potential_upper (b s : ℝ) (hb : 0 ≤ b) (hs : 0 ≤ s) :
    potential b s ≤ 2 * Real.pi * b := by
  have h1 : 0 ≤ Real.log (1 + (2*b*s)^2) / s :=
    div_nonneg (Real.log_nonneg (by nlinarith [sq_nonneg (2*b*s)])) hs
  have h2 := mul_le_mul_of_nonneg_left (Real.arctan_lt_pi_div_two (2*b*s)).le
    (show 0 ≤ 4*b by positivity)
  unfold potential
  linarith

private lemma potential_step (b s : ℝ) (hs : 0 < s) :
    Real.log (1 + (2*b*s)^2) / (s*(s+1)) ≤
      potential b (s+1) - potential b s := by
  have h := atan_increment b s (s+1) (by linarith)
  have H := (div_le_iff₀ (by linarith : 0 < s+1)).mpr
    (show Real.log (1 + (2*b*(s+1))^2) - Real.log (1 + (2*b*s)^2) ≤
      (4*b*(Real.arctan (2*b*(s+1)) - Real.arctan (2*b*s)))*(s+1) by linarith)
  have he : Real.log (1 + (2*b*s)^2) / (s*(s+1)) =
      Real.log (1 + (2*b*s)^2) / s - Real.log (1 + (2*b*s)^2) / (s+1) := by
    field_simp
    ring
  rw [he]
  unfold potential
  rw [sub_div] at H
  linarith

/-- Finite counterpart of the integral of log(1 + 4 b² s²) against ds/s². -/
theorem sum_log_kernel_le (b : ℝ) (hb : 0 ≤ b) {a n : ℕ} (ha : 0 < a) (han : a ≤ n) :
    (∑ k ∈ Finset.Ico a n, Real.log (1+(2*b*k)^2) / ((k : ℝ)*(k+1))) ≤ 2*Real.pi*b := by
  let F : ℕ → ℝ := fun k => potential b k
  calc
    _ ≤ ∑ k ∈ Finset.Ico a n, (F (k+1) - F k) := by
      refine Finset.sum_le_sum fun k hk => ?_
      have hk' := ha.trans_le (Finset.mem_Ico.mp hk).1
      simpa [F] using potential_step b k (by exact_mod_cast hk')
    _ = F n - F a := Finset.sum_Ico_sub F han
    _ ≤ _ := by
      exact (sub_le_self _ (potential_nonneg b a (by exact_mod_cast ha))).trans
        (potential_upper b n hb (by positivity))
end Littlewood

