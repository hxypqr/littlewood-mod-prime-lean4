import Littlewood.ModalDistance
import Littlewood.Integral
import Littlewood.Gram
import Littlewood.SampleDef

/-! Joining the rank, Gram and Fourier steps in Appendix A. -/

noncomputable section
namespace Littlewood

open Matrix Finset

variable {p : ℕ} [Fact p.Prime]

private lemma shift_modal_bound (f : ZMod p → ℤ) (a : ℤ) (c : ℚ) :
    modalDistance f ≤ (univ.filter fun x => ((f x - a : ℤ) : ℚ) ≠ c).card := by
  simpa only [Int.cast_sub, ne_eq, sub_eq_iff_eq_add] using
    modalDistance_le f (Int.cast : ℤ → ℚ) Int.cast_injective (c + (a : ℚ))

/-- The scalar rank bound is the only input from Lemma A.2. -/
theorem A1_from_rank
    (hrank : ∀ (g : ZMod p → ℚ) (m k : ℕ),
      (∀ c : ℚ, m ≤ (univ.filter fun x => g x ≠ c).card) →
      0 < k → k ≤ p →
      (k : ℝ)/8 * min 1 ((k : ℝ)*m/p) ≤ avgRank (Matrix.circulant g) k)
    (f : ZMod p → ℤ) (hm : 1 ≤ modalDistance f) :
    Real.log (1 + (modalDistance f : ℝ)) / 70 ≤ fourierMass f ∧
    max (1/2) (Real.log 5 / (16 * Real.pi) * Real.log ((modalDistance f : ℝ)/3) - 1/2)
      ≤ fourierMass f := by
  apply fourier_lower_bound f ((modalDistance_positive f).mp hm) _ hm (modalDistance_le_card f)
  intro a k hkp hkm
  have hp := (Fact.out : p.Prime).pos
  have hk : 0 < k := by
    by_contra! h
    have hk0 : k = 0 := by omega
    rw [hk0, zero_mul] at hkm
    omega
  let g := fun x => ((f x - a : ℤ) : ℚ)
  have hr := hrank g (modalDistance f) k (shift_modal_bound f a) hk hkp
  have hmin : 1 ≤ (k : ℝ)*modalDistance f/p := by
    rw [le_div_iff₀ (by exact_mod_cast hp : (0 : ℝ) < p), one_mul]
    exact_mod_cast hkm
  rw [min_eq_left hmin, mul_one] at hr
  apply le_trans (mul_le_mul_of_nonneg_left hr (Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 5)))
  have hgram := gram_log_rank_bound (Matrix.circulant (fun x => f x - a)) k (by rwa [ZMod.card])
  rw [ZMod.card] at hgram
  exact hgram

end Littlewood

