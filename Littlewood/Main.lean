import Littlewood.Bridge
import Littlewood.Rank

/-!
# Littlewood's problem modulo a prime

Theorem A.1 of Xiyu Hu, *Littlewood's Problem Modulo a Prime: Rank Rigidity,
Inverse Theory, and Sharp Bounds*. This proves the logarithmic lower bound
of Theorem 1.1 with explicit constants using the Appendix A argument.
-/

noncomputable section
namespace Littlewood

open Finset

variable {p : ℕ} [Fact p.Prime]

/-- Theorem A.1. The normalized nonzero Fourier mass of any integer-valued
function on a prime cycle is at least one seventieth of log(1 + m). -/
theorem theorem_A1 (f : ZMod p → ℤ) :
    Real.log (1 + (modalDistance f : ℝ)) / 70 ≤ fourierMass f := by
  by_cases hm : 1 ≤ modalDistance f
  · exact (A1_from_rank lemma_A2 f hm).1
  · have hz : modalDistance f = 0 := by omega
    rw [hz, Nat.cast_zero, add_zero, Real.log_one, zero_div]
    exact Finset.sum_nonneg fun r _ => coeffSize_nonneg f r

/-- The sharper two-term bound for nonconstant integer-valued functions. -/
theorem theorem_A1_sharp (f : ZMod p → ℤ) (hm : 1 ≤ modalDistance f) :
    max (1/2) (Real.log 5 / (16 * Real.pi) * Real.log ((modalDistance f : ℝ)/3) - 1/2)
      ≤ fourierMass f :=
  (A1_from_rank lemma_A2 f hm).2

/-- Equivalent statement with no project-specific definitions. The minimum
ranges over all real constants and the Fourier sums are normalized by p. -/
theorem theorem_A1_exp (f : ZMod p → ℤ) :
    Real.log (1 + ((sInf (Set.range fun c : ℝ =>
      (Finset.univ.filter fun x => (f x : ℝ) ≠ c).card) : ℕ) : ℝ)) / 70 ≤
      ∑ r ∈ Finset.univ.erase (0 : ZMod p), ‖(p : ℂ)⁻¹ *
        ∑ x : ZMod p, Complex.exp (-2 * Real.pi * Complex.I * (x.val : ℂ) * r.val / p) *
          (f x : ℂ)‖ := by
  rw [(modalDistance_isLeast f).csInf_eq]
  refine (theorem_A1 f).trans_eq (Finset.sum_congr rfl fun r _ => ?_)
  rw [coeffSize_exp, norm_mul, norm_inv, Complex.norm_natCast, div_eq_mul_inv, mul_comm]

/-- Indicator case, including the zero mode as in Theorem 1.1. -/
theorem indicator_A1 (A : Finset (ZMod p)) :
    Real.log (1 + ((min A.card (p - A.card) : ℕ) : ℝ)) / 70 ≤ fullFourierMass (indicator A) := by
  rw [← modalDistance_indicator]
  exact (theorem_A1 _).trans (fourierMass_le_full _)

/-- The indicator result stated entirely with exponential sums. -/
theorem indicator_A1_exp (A : Finset (ZMod p)) :
    Real.log (1 + ((min A.card (p - A.card) : ℕ) : ℝ)) / 70 ≤ (1 / (p : ℝ)) * ∑ r : ZMod p,
      ‖∑ x ∈ A, Complex.exp (2 * Real.pi * Complex.I * (x.val : ℂ) * r.val / p)‖ := by
  rw [← fullFourierMass_indicator]
  exact indicator_A1 A

end Littlewood

