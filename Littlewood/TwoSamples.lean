import Littlewood.Compare

/-! Double sampling. A single weighted inequality suffices for all sizes. -/
noncomputable section
namespace Littlewood
open Finset
open Classical
set_option maxHeartbeats 1200000

variable {p : ℕ} [Fact p.Prime] {Ω : Type} {E : Mean Ω} {P : Ω → Forecast (ZMod p)}
    {f : ZMod p → ℚ} {k ρ : ℝ}

private lemma against_fixed (h : Estimates E P f k ρ)
    (hk : 0 < k) (hρ : ρ ≤ 1 / 8)
    (g : ZMod p → ℚ) (hg : ∃ x y, g x ≠ g y)
    (hm : ∀ (z : ZMod p × ZMod p) a, a ≠ g (z.1-z.2) →
      (1 - 2 * ρ) / 2 ≤ E.eval (fun w => (P w).miss z a))
    (B : Forecast (ZMod p)) :
    (p:ℝ)*k*(1-2*ρ) * ((p:ℝ)-1 - B.val.rank - B.bad) ≤
      k^2 * (B.errors (Matrix.circulant f) + (p:ℝ)^2 * ρ / k) +
      (p:ℝ)^2 * ((B.val.rank : ℝ) + k * ρ) := by
  let A := Matrix.circulant g
  let T := Matrix.circulant f
  obtain ⟨s, hs, hr, hc, hn⟩ := exists_rank_matching (mask (A - B.val) B.rows B.cols)
  have hsize : (p:ℝ) - 1 - B.val.rank - B.bad ≤ s.card := by
    have h1 := rank_le_mask_sub A B.val B.rows B.cols
    have h2 := circulant_rank_lower g hg
    have h3 : p ≤ s.card + B.val.rank + B.rowsᶜ.card + B.colsᶜ.card + 1 := by
      change p - 1 ≤ A.rank at h2
      omega
    unfold Forecast.bad
    linarith [(show (p : ℝ) ≤ (s.card:ℝ) + B.val.rank + B.rowsᶜ.card + B.colsᶜ.card + 1 by exact_mod_cast h3)]
  have hb : (s.card : ℝ) * ((1-2*ρ)/2) ≤
      E.eval (fun w => ∑ z ∈ s, (P w).miss z (B.val z.1 z.2)) := by
    rw [E.sum, ← nsmul_eq_mul, ← sum_const]
    exact sum_le_sum fun z hz => hm z _ (Forecast.mask_nz A B z (hn z hz)).2.2
  have hu := E.mono fun w => Forecast.compare A T B (P w) s hr hc hn (p:ℝ) k
  rw [E.mul, E.add, E.mul, E.mul, E.add, E.add, E.const, E.const] at hu
  have hq : 0 ≤ 1 - 2*ρ := by linarith
  refine le_trans ?_ (hu.trans ?_)
  · refine le_trans ?_ (mul_le_mul_of_nonneg_left hb (by positivity))
    convert mul_le_mul_of_nonneg_left hsize
      (show 0 ≤ (p : ℝ)*k*(1-2*ρ) by positivity) using 1
    ring
  · exact add_le_add
      (mul_le_mul_of_nonneg_left (add_le_add le_rfl h.herr) (sq_nonneg _))
      (mul_le_mul_of_nonneg_left (add_le_add le_rfl h.hrank) (sq_nonneg _))

/-- Pool all sizes before making the modal decision. In the nonconstant
case, apply the comparison with a second sample, then average the first. -/
theorem Estimates.nonconstant_bound (h : Estimates E P f k ρ)
    (hk : 0 < k) (hρ : ρ ≤ 1 / 8)
    (g : ZMod p → ℚ) (hg : ∃ x y, g x ≠ g y)
    (hm : ∀ (z : ZMod p × ZMod p) a, a ≠ g (z.1-z.2) →
      (1 - 2 * ρ) / 2 ≤ E.eval (fun w => (P w).miss z a)) :
    (p:ℝ)*k*(1-2*ρ) * (p-1-k*ρ-2*p*ρ) ≤
      k^2 * ((p:ℝ)^2 * ρ / k + (p:ℝ)^2 * ρ / k) + (p:ℝ)^2 * (k*ρ + k*ρ) := by
  have hu := E.mono fun w => against_fixed h hk hρ g hg hm (P w)
  rw [E.mul, E.sub, E.sub, E.const, E.add, E.mul, E.mul, E.add, E.add, E.const, E.const] at hu
  have hq : 0 ≤ 1-2*ρ := by linarith
  refine le_trans ?_ (hu.trans ?_)
  · exact mul_le_mul_of_nonneg_left (sub_le_sub (sub_le_sub le_rfl h.hrank) h.hbad) (by positivity)
  · exact add_le_add
      (mul_le_mul_of_nonneg_left (add_le_add h.herr le_rfl) (sq_nonneg _))
      (mul_le_mul_of_nonneg_left (add_le_add h.hrank le_rfl) (sq_nonneg _))

end Littlewood
