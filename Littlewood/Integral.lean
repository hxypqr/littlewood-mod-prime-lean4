import Littlewood.Fourier
import Littlewood.IntegralSum

/-! Appendix A, final step. The integer-minor estimate is the input from the preceding step. -/

noncomputable section
namespace Littlewood

open Matrix Finset

/-- From Gram determinants at all scales for integer translates to both bounds of Theorem A.1. -/
theorem fourier_lower_bound {p : ℕ} [Fact p.Prime]
    (f : ZMod p → ℤ) (hf : ∃ x y, f x ≠ f y)
    (m : ℕ) (hm : 1 ≤ m) (hmp : m ≤ p)
    (hdet : ∀ c : ℤ, ∀ k : ℕ, k ≤ p → p ≤ k*m →
      Real.log 5 * ((k : ℝ)/8) ≤ Real.log
        (1 + ((2 : ℝ)*k/p)^2 • (((Matrix.circulant (fun x => f x - c)).map (Int.cast : ℤ → ℝ)) *
          ((Matrix.circulant (fun x => f x - c)).map (Int.cast : ℤ → ℝ))ᵀ) : Matrix _ _ ℝ).det) :
    Real.log (1 + (m : ℝ)) / 70 ≤ fourierMass f ∧
    max (1/2) (Real.log 5 / (16 * Real.pi) * Real.log ((m : ℝ)/3) - 1/2) ≤ fourierMass f := by
  have hh := half_le_fourierMass f hf
  obtain ⟨c, hc⟩ := center_coeff f
  let g := fun x => f x - c
  have h : Real.log 5 / (16 * Real.pi) * Real.log ((m : ℝ)/3) ≤ ∑ r, coeffSize g r := by
    apply sum_log_bound (coeffSize g) (coeffSize_nonneg g) hm hmp
    intro k hk hkm
    rw [← log_gram_fourier]
    exact hdet c k hk hkm
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : ZMod p))] at h
  change _ ≤ coeffSize g 0 + fourierMass (fun x => f x - c) at h
  rw [fourierMass_shift] at h
  change coeffSize g 0 ≤ 1/2 at hc
  have hl : Real.log 5 / (16 * Real.pi) * Real.log ((m : ℝ)/3) - 1/2 ≤ fourierMass f := by
    linarith
  exact ⟨one_seventieth (by exact_mod_cast hm) hh hl, max_le hh hl⟩

end Littlewood

