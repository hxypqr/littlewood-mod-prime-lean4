import Littlewood.Ensemble
noncomputable section
namespace Littlewood
open Finset
open Classical
variable {p : ℕ} [Fact p.Prime] {Ω : Type}

theorem Estimates.constant_bound {E : Mean Ω} {P : Ω → Forecast (ZMod p)}
    {f : ZMod p → ℚ} {k ρ : ℝ} (h : Estimates E P f k ρ)
    (m : ℕ) (hm : ∀ c : ℚ, m ≤ (univ.filter fun x => f x ≠ c).card)
    (hρ : ρ ≤ 1/8) (c : ℚ)
    (hc : ∀ (z : ZMod p × ZMod p) a, a ≠ c →
      (1 - 2 * ρ) / 2 ≤ E.eval (fun w => (P w).miss z a)) :
    p * (m:ℝ) * ((1 - 2*ρ) / 2) ≤ (p:ℝ)^2 * ρ / k := by
  apply le_trans _ h.herr
  unfold Forecast.errors
  rw [E.sum, Fintype.sum_prod_type_right, mul_assoc]
  calc
    _ = ∑ _y : ZMod p, (m:ℝ) * ((1 - 2 * ρ) / 2) := by simp [ZMod.card]
    _ ≤ _ := by
      refine sum_le_sum fun y _ => ?_
      rw [← Equiv.sum_comp (Equiv.addRight y)]
      calc
        _ ≤ ∑ _x ∈ univ.filter (fun x => f x ≠ c), (1-2*ρ)/2 := by
          rw [sum_const, nsmul_eq_mul]
          exact mul_le_mul_of_nonneg_right (by exact_mod_cast hm c) (by linarith)
        _ ≤ _ := by
          rw [sum_filter]
          refine sum_le_sum fun x _ => ?_
          simp only [Equiv.coe_addRight, Matrix.circulant_apply, add_sub_cancel_right]
          split
          · exact hc (x+y,y) _ ‹_›
          · rw [← E.const 0]
            exact E.mono fun w => Forecast.miss_nn _ _ _
end Littlewood
