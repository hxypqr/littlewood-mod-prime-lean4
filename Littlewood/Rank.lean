import Littlewood.RankBase
import Littlewood.Numbers
import Littlewood.Translate
import Littlewood.TwoSamples
import Littlewood.Const

/-! Lower bound on the mean rank in Appendix A. -/
noncomputable section
namespace Littlewood
open Finset Matrix
open scoped BigOperators

theorem lemma_A2 {p : ℕ} [Fact p.Prime] (f : ZMod p → ℚ) (m k : ℕ)
    (hm : ∀ c : ℚ, m ≤ (Finset.univ.filter fun x => f x ≠ c).card)
    (hk : 0 < k) (hkp : k ≤ p) :
    (k : ℝ) / 8 * min 1 ((k:ℝ)*m/p) ≤ avgRank (Matrix.circulant f) k := by
  let A := avgRank (Matrix.circulant f) k
  have hnn : 0 ≤ A := Finset.expect_nonneg fun _ _ =>
    Finset.expect_nonneg fun _ _ => Nat.cast_nonneg _
  have hp : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  by_cases hm0 : m = 0
  · simpa [hm0] using hnn
  have hf : ∃ x y, f x ≠ f y := by
    by_contra! hc
    have hh := hm (f 0)
    have he : (univ.filter fun x => f x ≠ f 0).card = 0 :=
      Finset.card_filter_eq_zero_iff.mpr fun x _ hne => hne (hc x 0)
    omega
  rcases hkp.eq_or_lt with h | hkp'
  · subst k
    have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).two_le
    apply le_trans _ (avgRank_full f hf)
    calc
      _ ≤ (p : ℝ)/8 * 1 := mul_le_mul_of_nonneg_left (min_le_left _ _) (by positivity)
      _ ≤ _ := by linarith
  by_cases hsmall : k ≤ 2
  · apply le_trans _ (avgRank_support f hm hk hkp)
    calc
      _ ≤ (k : ℝ)/8 * (k*m/p) := mul_le_mul_of_nonneg_left (min_le_right _ _) (by positivity)
      _ = ((k : ℝ)^2/8)*(m/p) := by ring
      _ ≤ _ := mul_le_of_le_one_left (by positivity) (by
        have ht : (k : ℝ) ≤ 2 := by exact_mod_cast hsmall
        nlinarith)
  let ρ := A / (k : ℝ)
  have hρ : 0 ≤ ρ := div_nonneg hnn hk'.le
  have he : (k : ℝ) * ρ = A := mul_div_cancel₀ A hk'.ne'
  change _ ≤ A
  by_contra! h
  have hl : ρ < 1/8 * min 1 ((k : ℝ)*m/p) := by
    apply lt_of_mul_lt_mul_left _ hk'.le
    rw [he]
    linarith
  have hsmall' : ρ ≤ 1/8 := by
    have hs := hl.trans_le (mul_le_mul_of_nonneg_left (min_le_left _ _) (by norm_num))
    linarith
  have hk3 : (3:ℝ) ≤ k := by exact_mod_cast (show 3 ≤ k by omega)
  have hb : (k:ℝ)^2/p ≤ k*ρ := he.symm ▸ avgRank_sq f hf hk hkp'
  obtain ⟨Ω,E,P,hE⟩ := exists_estimates f k hk hkp
  obtain ⟨g,hg⟩ := hE.modal
  apply numerical_contradiction hp hk3 hρ hb hl
  by_cases hn : ∃ x y, g x ≠ g y
  · exact Or.inr (hE.nonconstant_bound hk' hsmall' g hn hg)
  · push Not at hn
    left
    apply hE.constant_bound m hm hsmall' (g 0)
    intro z a ha
    apply hg z a
    rwa [hn _ 0]

end Littlewood

