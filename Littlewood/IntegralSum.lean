import Littlewood.IntegralKernel

/-! Partial summation of the logarithmic determinant inequalities. -/

noncomputable section
namespace Littlewood

open Real Finset

private theorem log_step_le {k : ℝ} (hk : 0 < k) :
    Real.log (k + 1 + 1) - Real.log (k + 1) ≤ 1 / (k + 1) := by
  have h : 0 < k + 1 := by positivity
  rw [← Real.log_div (by positivity) h.ne']
  apply (Real.log_le_sub_one_of_pos (by positivity)).trans
  exact le_of_eq (by field_simp; ring)

private theorem telescoping_step {ι : Type} [Fintype ι] (b : ι → ℝ) {k : ℝ} (hk : 0 < k)
    (h : Real.log 5 * (k/8) ≤ ∑ r, Real.log (1 + (2*b r*k)^2)) :
    Real.log 5 / 8 * (Real.log (k+1+1) - Real.log (k+1)) ≤
      ∑ r, Real.log (1 + (2*b r*k)^2) / (k*(k+1)) := by
  rw [← Finset.sum_div]
  calc
    _ ≤ Real.log 5 / 8 * (1 / (k+1)) := by
      exact mul_le_mul_of_nonneg_left (log_step_le hk)
        (div_nonneg (Real.log_nonneg (by norm_num)) (by norm_num))
    _ = Real.log 5 * (k/8) / (k*(k+1)) := by field_simp
    _ ≤ _ := div_le_div_of_nonneg_right h (by positivity)

private theorem log_endpoints {p m : ℕ} (hm : 1 ≤ m) (hmp : m ≤ p) :
    Real.log ((m : ℝ)/3) ≤ Real.log ((↑(p+1 : ℕ) : ℝ)+1) -
      Real.log ((↑(p/m+1 : ℕ) : ℝ)+1) := by
  have hh : 0 < (m : ℝ) := by exact_mod_cast hm
  have hm' : (m : ℝ) ≤ p := by exact_mod_cast hmp
  have hd : (↑(p/m : ℕ) : ℝ) * m ≤ p := by exact_mod_cast Nat.div_mul_le_self p m
  rw [← Real.log_div (by positivity) (by positivity)]
  apply Real.log_le_log (by positivity)
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  push_cast
  nlinarith

/-- Given the family (A.3) of determinant bounds, sum over integer scales.
The starting scale is floor(p/m)+1, sufficient for the stated factor 3. -/
theorem sum_log_bound {ι : Type} [Fintype ι] (b : ι → ℝ) (hb : ∀ r, 0 ≤ b r)
    {p m : ℕ} (hm : 1 ≤ m) (hmp : m ≤ p)
    (h : ∀ k : ℕ, k ≤ p → p ≤ k*m →
      Real.log 5 * ((k : ℝ)/8) ≤ ∑ r, Real.log (1 + (2*b r*k)^2)) :
    Real.log 5 / (16 * Real.pi) * Real.log ((m : ℝ)/3) ≤ ∑ r, b r := by
  let a := p/m+1
  have ha : 0 < a := Nat.succ_pos _
  have han : a ≤ p+1 := Nat.succ_le_succ (Nat.div_le_self p m)
  let F := fun k : ℕ => Real.log ((k : ℝ)+1)
  have H : Real.log 5 / 8 * Real.log ((m : ℝ)/3) ≤ 2 * Real.pi * ∑ r, b r := by
    calc
      _ ≤ Real.log 5 / 8 * (F (p+1) - F a) :=
        mul_le_mul_of_nonneg_left (log_endpoints hm hmp)
          (div_nonneg (Real.log_nonneg (by norm_num)) (by norm_num))
      _ = ∑ k ∈ Finset.Ico a (p+1), Real.log 5 / 8 * (F (k+1) - F k) := by
        rw [← Finset.mul_sum, Finset.sum_Ico_sub F han]
      _ ≤ ∑ k ∈ Finset.Ico a (p+1), ∑ r, Real.log (1+(2*b r*k)^2) / ((k : ℝ)*(k+1)) := by
        refine Finset.sum_le_sum fun k hk => ?_
        obtain ⟨hk1,hk2⟩ := Finset.mem_Ico.mp hk
        have hk3 : 0 < (k : ℝ) := by exact_mod_cast ha.trans_le hk1
        have hkm : p ≤ k*m := by
          have hd := Nat.div_add_mod p m
          have he := Nat.mod_lt p hm
          have hd' := Nat.mul_le_mul_right m hk1
          dsimp [a] at hd'
          rw [Nat.add_mul, one_mul, Nat.mul_comm (p/m)] at hd'
          omega
        simpa only [F, Nat.cast_add, Nat.cast_one] using
          telescoping_step b hk3 (h k (by omega) hkm)
      _ = ∑ r, ∑ k ∈ Finset.Ico a (p+1), Real.log (1+(2*b r*k)^2) / ((k : ℝ)*(k+1)) := by
        rw [Finset.sum_comm]
      _ ≤ ∑ r, 2 * Real.pi * b r := by
        exact Finset.sum_le_sum fun r _ => sum_log_kernel_le (b r) (hb r) ha han
      _ = _ := (Finset.mul_sum _ _ _).symm
  rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
  linarith

/-- The numerical reduction from the sharper two-term estimate to 1/70. -/
theorem one_seventieth {m M : ℝ} (hm : 1 ≤ m) (hh : 1/2 ≤ M)
    (hlog : Real.log 5 / (16 * Real.pi) * Real.log (m/3) - 1/2 ≤ M) :
    Real.log (1+m) / 70 ≤ M := by
  by_cases h : Real.log (1+m) ≤ 35
  · linarith
  have hc : (0.032 : ℝ) ≤ Real.log 5 / (16 * Real.pi) := by
    rw [le_div_iff₀ (by positivity)]
    linarith [Real.log_five_gt_d9, Real.pi_lt_d6]
  have he : Real.log (1+m) ≤ Real.log (m/3) + 2 := by
    have hm0 : 0 < m := by linarith
    calc
      _ ≤ Real.log (2*m) := Real.log_le_log (by positivity) (by linarith)
      _ ≤ _ := by
        rw [Real.log_mul (by norm_num) hm0.ne', Real.log_div hm0.ne' (by norm_num)]
        linarith [Real.log_two_lt_d9, Real.log_three_lt_d9]
  have h0 : 0 ≤ Real.log (m/3) := by linarith
  linarith [mul_le_mul_of_nonneg_right hc h0]

end Littlewood

