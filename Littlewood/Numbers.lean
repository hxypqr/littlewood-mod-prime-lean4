import Mathlib

/-! # Final numerical contradiction in the local rank estimate -/

namespace Littlewood

/-- Either the modal value is constant, or the matching estimate applies.
Together with the elementary rank bound both alternatives rule out a
mean rank ratio smaller than one eighth of the required scale. -/
theorem numerical_contradiction {p k m ρ : ℝ} (hp : 0 < p) (hk : 3 ≤ k) (hρ : 0 ≤ ρ)
    (hbase : k^2 / p ≤ k * ρ) (hlow : ρ < 1/8 * min 1 (k*m/p))
    (halt : p * m * ((1 - 2*ρ) / 2) ≤ p^2 * ρ / k ∨
      p*k*(1-2*ρ) * (p-1-k*ρ-2*p*ρ) ≤
        k^2 * (p^2 * ρ / k + p^2 * ρ / k) + p^2 * (k*ρ + k*ρ)) : False := by
  have hk' : 0 < k := by linarith
  have hsmall : ρ < 1/8 := by
    have h := hlow.trans_le (mul_le_mul_of_nonneg_left (min_le_left _ _) (by norm_num))
    simpa only [mul_one] using h
  have hq : 3/4 < 1 - 2*ρ := by linarith
  rcases halt with hc | hn
  · have hm : 8 * p * ρ < k*m := by
      have h := hlow.trans_le (mul_le_mul_of_nonneg_left (min_le_right _ _) (by norm_num))
      rw [← mul_div_assoc, lt_div_iff₀ hp] at h
      linarith
    have hkm : 0 < k*m := lt_of_le_of_lt (by positivity) hm
    have h₁ : k*m * (1-2*ρ) ≤ 2 * p * ρ := by
      apply le_of_mul_le_mul_left _ hp
      have h := (le_div_iff₀ hk').mp hc
      linarith only [h]
    have h₂ := mul_lt_mul_of_pos_left hq hkm
    linarith only [h₁, h₂, hm, hkm]
  · have hkp : k ≤ p*ρ := by
      apply le_of_mul_le_mul_left _ hk'
      linarith only [(div_le_iff₀ hp).mp hbase]
    have hpr := mul_lt_mul_of_pos_left hsmall hp
    have hkr := mul_lt_mul_of_pos_left hsmall hk'
    have hrem : 2/3 * p < p-1-k*ρ-2*p*ρ := by
      linarith only [hk, hkp, hpr, hkr]
    have hprod : p/2 < (1-2*ρ) * (p-1-k*ρ-2*p*ρ) := by
      calc
        _ = (3/4) * (2/3 * p) := by ring
        _ < _ := mul_lt_mul_of_pos_right hq (by positivity)
        _ < _ := mul_lt_mul_of_pos_left hrem (by linarith)
    have he : k^2 * (p^2 * ρ / k + p^2 * ρ / k) + p^2 * (k*ρ + k*ρ) =
        p*k * (4 * (p*ρ)) := by
      field_simp
      ring
    rw [he, mul_assoc (p*k)] at hn
    have ha := le_of_mul_le_mul_left hn (show 0 < p*k by positivity)
    linarith only [ha, hpr, hprod]

end Littlewood
