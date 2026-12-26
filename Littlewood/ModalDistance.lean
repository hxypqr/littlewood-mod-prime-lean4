import Littlewood.Fourier

/-! Modal distance and the indicator case, including the usual exponential sums. -/

noncomputable section
namespace Littlewood

open Finset Matrix ZMod
open scoped BigOperators ComplexConjugate

variable {p : ℕ} [Fact p.Prime]

/-- Minimum number of exceptions to any value attained by f. -/
def modalDistance (f : ZMod p → ℤ) : ℕ :=
  sInf (Set.range fun y => (univ.filter fun x => f x ≠ f y).card)

theorem modalDistance_attained (f : ZMod p → ℤ) :
    ∃ y, (univ.filter fun x => f x ≠ f y).card = modalDistance f :=
  Nat.sInf_mem (Set.range_nonempty _)

theorem modalDistance_le_card (f : ZMod p → ℤ) : modalDistance f ≤ p := by
  obtain ⟨y,hy⟩ := modalDistance_attained f
  rw [← hy]
  exact (Finset.card_le_univ _).trans_eq (ZMod.card p)

/-- Constants outside the image cannot decrease the number of exceptions. -/
theorem modalDistance_le {α : Type} [DecidableEq α] (f : ZMod p → ℤ)
    (e : ℤ → α) (he : Function.Injective e) (c : α) :
    modalDistance f ≤ (univ.filter fun x => e (f x) ≠ c).card := by
  by_cases h : ∃ y, e (f y) = c
  · obtain ⟨y,rfl⟩ := h
    have H : modalDistance f ≤ (univ.filter fun x => f x ≠ f y).card :=
      Nat.sInf_le ⟨y, rfl⟩
    simpa only [ne_eq, he.eq_iff] using H
  · push Not at h
    simpa [h, ZMod.card] using modalDistance_le_card f

/-- The finite definition agrees with distance to the best real constant. -/
theorem modalDistance_isLeast (f : ZMod p → ℤ) :
    IsLeast (Set.range fun c : ℝ => (univ.filter fun x => (f x : ℝ) ≠ c).card)
      (modalDistance f) := by
  constructor
  · obtain ⟨y,hy⟩ := modalDistance_attained f
    refine ⟨(f y : ℝ), ?_⟩
    simpa using hy
  · rintro _ ⟨c,rfl⟩
    exact modalDistance_le f (Int.cast : ℤ → ℝ) Int.cast_injective c

theorem modalDistance_positive (f : ZMod p → ℤ) :
    1 ≤ modalDistance f ↔ ∃ x y, f x ≠ f y := by
  constructor
  · intro h
    obtain ⟨y,hy⟩ := modalDistance_attained f
    rw [← hy] at h
    obtain ⟨x,hx⟩ := Finset.card_pos.mp h
    exact ⟨x,y,(Finset.mem_filter.mp hx).2⟩
  · rintro ⟨x,y,hxy⟩
    obtain ⟨z,hz⟩ := modalDistance_attained f
    rw [← hz]
    apply Finset.card_pos.mpr
    by_cases hx : f x = f z
    · exact ⟨y,mem_filter.mpr ⟨mem_univ _, fun hy => hxy (hx.trans hy.symm)⟩⟩
    · exact ⟨x,mem_filter.mpr ⟨mem_univ _, hx⟩⟩

/-- The integer-valued indicator function of a subset of the prime cycle. -/
def indicator (A : Finset (ZMod p)) : ZMod p → ℤ := fun x => if x ∈ A then 1 else 0

theorem modalDistance_indicator (A : Finset (ZMod p)) :
    modalDistance (indicator A) = min A.card (p - A.card) := by
  have h0 : (univ.filter fun x => indicator A x ≠ 0).card = A.card := by
    congr 1
    ext x
    by_cases hx : x ∈ A <;> simp [indicator, hx]
  have h1 : (univ.filter fun x => indicator A x ≠ 1).card = p - A.card := by
    have hc := Finset.card_compl A
    rw [ZMod.card] at hc
    rw [← hc]
    congr 1
    ext x
    by_cases hx : x ∈ A <;> simp [indicator, hx]
  apply le_antisymm
  · apply le_min
    · rw [← h0]
      exact modalDistance_le (indicator A) id Function.injective_id 0
    · rw [← h1]
      exact modalDistance_le (indicator A) id Function.injective_id 1
  · obtain ⟨y,hy⟩ := modalDistance_attained (indicator A)
    rw [← hy]
    by_cases h : y ∈ A
    · rw [show indicator A y = 1 by simp [indicator, h], h1]
      exact min_le_right _ _
    · rw [show indicator A y = 0 by simp [indicator, h], h0]
      exact min_le_left _ _

/-- The full Fourier algebra norm, including the zero mode. -/
def fullFourierMass (f : ZMod p → ℤ) : ℝ := ∑ r, coeffSize f r

theorem fourierMass_le_full (f : ZMod p → ℤ) : fourierMass f ≤ fullFourierMass f := by
  unfold fullFourierMass
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : ZMod p))]
  exact le_add_of_nonneg_left (coeffSize_nonneg f 0)

theorem coeffSize_exp (f : ZMod p → ℤ) (r : ZMod p) :
    coeffSize f r =
      ‖∑ x : ZMod p, Complex.exp (-2 * Real.pi * Complex.I * (x.val : ℂ) * r.val / p) *
        (f x : ℂ)‖ / (p : ℝ) := by
  unfold coeffSize
  rw [ZMod.dft_apply]
  congr 2
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [smul_eq_mul]
  have hx : -(x * r) = ((-((x.val : ℤ) * (r.val : ℤ)) : ℤ) : ZMod p) := by
    simp
  rw [hx, ZMod.stdAddChar_coe]
  push_cast
  congr 2
  ring

theorem fullFourierMass_indicator (A : Finset (ZMod p)) :
    fullFourierMass (indicator A) = (1 / (p : ℝ)) * ∑ r : ZMod p,
      ‖∑ x ∈ A, Complex.exp (2 * Real.pi * Complex.I * (x.val : ℂ) * r.val / p)‖ := by
  unfold fullFourierMass
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [coeffSize_exp, ← Complex.norm_conj, map_sum, one_div, mul_comm ((p : ℝ)⁻¹), ← div_eq_mul_inv]
  have h (x : ZMod p) :
      conj (Complex.exp (-2 * Real.pi * Complex.I * (x.val : ℂ) * r.val / p) *
        (indicator A x : ℂ)) =
      if x ∈ A then Complex.exp (2 * Real.pi * Complex.I * (x.val : ℂ) * r.val / p) else 0 := by
    by_cases hx : x ∈ A
    · simp only [indicator, if_pos hx, Int.cast_one, mul_one, ← Complex.exp_conj,
        map_div₀, map_mul, map_neg, map_ofNat, map_natCast, Complex.conj_ofReal, Complex.conj_I]
      congr 1
      ring
    · simp [hx, indicator]
  simp_rw [h]
  rw [Finset.sum_ite_mem, Finset.univ_inter]

end Littlewood

