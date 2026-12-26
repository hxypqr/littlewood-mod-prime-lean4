import Littlewood.Ensemble
import Littlewood.Sampling
import Littlewood.Predict

/-! Symmetrization by a uniform common translation.
The sampled matrix determines a predictor with arbitrary interpolation choices.
Translating the whole forecast makes its law stationary, without any invariance
requirement on those choices. -/

noncomputable section
namespace Littlewood
open Finset Matrix
open scoped Classical BigOperators

namespace Translate
variable {p : ℕ} [Fact p.Prime]

abbrev Space (p : ℕ) := Finset (ZMod p) × Finset (ZMod p) × ZMod p

lemma sample_const (k : ℕ) (hk : 0 < k) (hkp : k ≤ p) (a : ℝ) :
    sample (ZMod p) k (fun _ _ => a) = a := by
  have hk' : (range k).Nonempty := ⟨0, mem_range.mpr hk⟩
  have hp' (s : ℕ) (hs : s ∈ range k) : (univ.powersetCard s : Finset (Finset (ZMod p))).Nonempty := by
    rw [powersetCard_nonempty, card_univ, ZMod.card]
    exact (mem_range.mp hs).le.trans hkp
  unfold sample
  conv_rhs => rw [← expect_const hk' a]
  refine expect_congr rfl fun s hs => ?_
  conv_rhs => rw [← expect_const hk' a]
  refine expect_congr rfl fun t ht => ?_
  simp only [expect_const (hp' t ht), expect_const (hp' s hs)]

lemma sample_mono (k : ℕ) {f g : Finset (ZMod p) → Finset (ZMod p) → ℝ}
    (h : ∀ R C, f R C ≤ g R C) : sample (ZMod p) k f ≤ sample (ZMod p) k g :=
  expect_le_expect fun _ _ => expect_le_expect fun _ _ =>
    expect_le_expect fun R _ => expect_le_expect fun C _ => h R C

lemma sample_add (k : ℕ) (f g : Finset (ZMod p) → Finset (ZMod p) → ℝ) :
    sample (ZMod p) k (fun R C => f R C + g R C) =
      sample (ZMod p) k f + sample (ZMod p) k g := by
  simp only [sample, expect_add_distrib]

lemma sample_mul (k : ℕ) (a : ℝ) (f : Finset (ZMod p) → Finset (ZMod p) → ℝ) :
    sample (ZMod p) k (fun R C => a * f R C) = a * sample (ZMod p) k f := by
  simp only [sample, mul_expect]

def mean (k : ℕ) (hk : 0 < k) (hkp : k ≤ p) : Mean (Space p) where
  eval f := sample (ZMod p) k fun R C => 𝔼 u : ZMod p, f (R, C, u)
  const a := by simp only [Fintype.expect_const, sample_const k hk hkp]
  add f g := by simp only [expect_add_distrib, sample_add]
  mul a f := by simp only [← mul_expect, sample_mul]
  mono h := sample_mono k fun R C => expect_le_expect fun u _ => h (R, C, u)

variable (T : Matrix (ZMod p) (ZMod p) ℚ)
variable (R C : Finset (ZMod p))

def shifted (w : Space p) : Forecast (ZMod p) where
  val := (predM T w.1 w.2.1).submatrix (· + w.2.2) (· + w.2.2)
  rows := univ.filter fun i => goodRow T w.1 w.2.1 (i + w.2.2)
  cols := univ.filter fun j => goodCol T w.1 w.2.1 (j + w.2.2)

lemma shifted_rank (u : ZMod p) :
    ((shifted T (R, C, u)).val.rank : ℝ) ≤ (rk T R C : ℝ) := by
  exact_mod_cast ((predM T R C).rank_submatrix_le (· + u) (· + u)).trans
    (predM_rank_le T R C)

lemma shifted_miss (u : ZMod p) (z : ZMod p × ZMod p) (a : ℚ) :
    (shifted T (R, C, u)).miss z a =
      if goodRow T R C (z.1 + u) ∧ goodCol T R C (z.2 + u) ∧
        predM T R C (z.1 + u) (z.2 + u) ≠ a then 1 else 0 := by
  simp [Forecast.miss, shifted]

lemma stationary (z : ZMod p × ZMod p) (a : ℚ) :
    (𝔼 u : ZMod p, (shifted T (R, C, u)).miss z a) =
      𝔼 u : ZMod p, (shifted T (R, C, u)).miss (z.1 - z.2, 0) a := by
  refine Fintype.expect_equiv (Equiv.addLeft z.2) _ _ fun u => ?_
  simp [shifted_miss, ← add_assoc]

lemma shifted_errors (f : ZMod p → ℚ) (u : ZMod p) :
    (shifted (circulant f) (R, C, u)).errors (circulant f) =
      ∑ z : ZMod p × ZMod p,
        if goodRow (circulant f) R C z.1 ∧ goodCol (circulant f) R C z.2 ∧
          predM (circulant f) R C z.1 z.2 ≠ circulant f z.1 z.2 then (1 : ℝ) else 0 := by
  unfold Forecast.errors
  refine Fintype.sum_equiv (Equiv.prodCongr (Equiv.addRight u) (Equiv.addRight u)) _ _
    fun z => ?_
  simp [shifted_miss, circulant_apply]

lemma bad_shift (q : ZMod p → Prop) [DecidablePred q] (u : ZMod p) :
    (((univ.filter fun i => q (i + u))ᶜ.card : ℕ) : ℝ) =
      ∑ i, if q i then (0 : ℝ) else 1 := by
  rw [← Equiv.sum_comp (Equiv.addRight u) (fun i => if q i then (0 : ℝ) else 1)]
  rw [← show (∑ i, if i ∈ (univ.filter fun j => q (j + u))ᶜ then (1 : ℝ) else 0) =
      (((univ.filter fun j => q (j + u))ᶜ.card : ℕ) : ℝ) by rw [sum_boole]; simp]
  refine sum_congr rfl fun i _ => ?_
  by_cases h : q (i + u) <;> simp [h]

def badRows : ℝ := ∑ x, if goodRow T R C x then (0 : ℝ) else 1

def badCols : ℝ := ∑ y, if goodCol T R C y then (0 : ℝ) else 1

lemma shifted_bad (u : ZMod p) :
    (shifted T (R, C, u)).bad = badRows T R C + badCols T R C := by
  unfold Forecast.bad shifted badRows badCols
  exact congrArg₂ (· + ·) (bad_shift (goodRow T R C) u) (bad_shift (goodCol T R C) u)

lemma joint_point (u : ZMod p) (z : ZMod p × ZMod p) (a b : ℚ) (hab : a ≠ b) :
    (1 : ℝ) ≤ ((shifted T (R,C,u)).miss z a + (shifted T (R,C,u)).miss z b) +
      ((if goodRow T R C (z.1 + u) then (0 : ℝ) else 1) +
       (if goodCol T R C (z.2 + u) then (0 : ℝ) else 1)) := by
  rw [shifted_miss, shifted_miss]
  by_cases hr : goodRow T R C (z.1 + u)
  · by_cases hc : goodCol T R C (z.2 + u)
    · by_cases ha : predM T R C (z.1 + u) (z.2 + u) = a
      · simp [hr, hc, ha, hab]
      · simp only [hr, hc, ha, ne_eq, not_false_eq_true, and_self, if_true]
        split <;> norm_num
    · simp [hc, hr]
  · by_cases hc : goodCol T R C (z.2 + u) <;> norm_num [hc, hr]

lemma joint_sum (z : ZMod p × ZMod p) (a b : ℚ) (hab : a ≠ b) :
    (p : ℝ) ≤ (p : ℝ) * ((𝔼 u : ZMod p, (shifted T (R,C,u)).miss z a) +
       (𝔼 u : ZMod p, (shifted T (R,C,u)).miss z b)) + (badRows T R C + badCols T R C) := by
  have h := Finset.sum_le_sum (s := univ) fun u _ => joint_point T R C u z a b hab
  rw [sum_const, nsmul_eq_mul, mul_one, card_univ, ZMod.card, sum_add_distrib,
    sum_add_distrib, sum_add_distrib] at h
  have hr : (∑ u : ZMod p, if goodRow T R C (z.1 + u) then (0 : ℝ) else 1) = badRows T R C :=
    Equiv.sum_comp (Equiv.addLeft z.1) fun i => if goodRow T R C i then (0 : ℝ) else 1
  have hc : (∑ u : ZMod p, if goodCol T R C (z.2 + u) then (0 : ℝ) else 1) = badCols T R C :=
    Equiv.sum_comp (Equiv.addLeft z.2) fun i => if goodCol T R C i then (0 : ℝ) else 1
  have hp : (p : ℝ) ≠ 0 := by exact_mod_cast (Fact.out : Nat.Prime p).ne_zero
  rw [hr, hc] at h
  rw [expect_eq_sum_div_card, expect_eq_sum_div_card, card_univ, ZMod.card,
    mul_add, mul_div_cancel₀ _ hp, mul_div_cancel₀ _ hp]
  exact h

lemma total_bad (k : ℕ) (hk : 0 < k) (hkp : k ≤ p) :
    sample (ZMod p) k (fun R C => badRows T R C + badCols T R C) ≤
      2 * (p : ℝ) * (avgRank T k / k) := by
  have hkc : k ≤ Fintype.card (ZMod p) := by rwa [ZMod.card]
  have hr := sample_badRow_le T k hk hkc
  have hc := sample_badCol_le T k hk hkc
  rw [ZMod.card] at hr hc
  rw [sample_add]
  unfold badRows badCols
  linarith

lemma joint_bound (k : ℕ) (hk : 0 < k) (hkp : k ≤ p)
    (z : ZMod p × ZMod p) (a b : ℚ) (hab : a ≠ b) :
    1 - 2 * (avgRank T k / k) ≤
      (mean k hk hkp).eval (fun w => (shifted T w).miss z a) +
      (mean k hk hkp).eval (fun w => (shifted T w).miss z b) := by
  have h := sample_mono (p := p) k (fun R C => joint_sum T R C z a b hab)
  rw [sample_const k hk hkp, sample_add, sample_mul, sample_add] at h
  have hbad := total_bad T k hk hkp
  have hp : (0 : ℝ) < p := by exact_mod_cast (Fact.out : Nat.Prime p).pos
  apply le_of_mul_le_mul_left _ hp
  simp only [mean]
  linarith

end Translate

open Translate

/-- Independently sample the row and column sets, then translate their forecast
by an independent uniform element of the group. -/
theorem exists_estimates {p : ℕ} [Fact p.Prime] (f : ZMod p → ℚ) (k : ℕ)
    (hk : 0 < k) (hkp : k ≤ p) :
    ∃ (Ω : Type) (E : Mean Ω) (P : Ω → Forecast (ZMod p)),
      Estimates E P f k (avgRank (Matrix.circulant f) k / k) := by
  have hkc : k ≤ Fintype.card (ZMod p) := by rwa [ZMod.card]
  refine ⟨Space p, mean k hk hkp, shifted (circulant f), ?_, ?_, ?_, ?_, ?_⟩
  · have hk' : (k : ℝ) ≠ 0 := by exact_mod_cast hk.ne'
    rw [mul_div_cancel₀ _ hk']
    refine le_trans ?_ (sample_rank_le (circulant f) k hk hkc)
    refine sample_mono k fun R C => ?_
    exact expect_le Finset.univ_nonempty fun u _ => shifted_rank _ _ _ u
  · simp only [mean, shifted_bad, Fintype.expect_const]
    exact total_bad _ k hk hkp
  · have he := sample_errors_le (circulant f) k hk hkc
    rw [ZMod.card] at he
    simp only [mean, shifted_errors, Fintype.expect_const]
    exact he
  · intro z a
    exact congrArg (sample (ZMod p) k) (funext fun R => funext fun C =>
      stationary (circulant f) R C z a)
  · exact joint_bound _ k hk hkp

end Littlewood
