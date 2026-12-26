import Littlewood.SampleDef

/-! # First differences on the layers of a Boolean lattice

A uniform sample of size s together with one new index gives a uniform
sample of size s + 1. We prove this by counting marked subsets in both
directions, then telescope over the sample size.
-/

noncomputable section
namespace Littlewood.Layers
open Finset
open scoped BigOperators

variable {ι : Type} [Fintype ι] [DecidableEq ι]

def level (k : ℕ) (f : Finset ι → ℝ) : ℝ :=
  𝔼 R ∈ univ.powersetCard k, f R

def below (k : ℕ) (f : Finset ι → ℝ) : ℝ :=
  𝔼 s ∈ range k, level s f

def inc (f : Finset ι → ℝ) (R : Finset ι) : ℝ :=
  ∑ x, (f (insert x R) - f R)

lemma marked_subsets (s : ℕ) (f : Finset ι → ℝ) :
    (∑ R ∈ univ.powersetCard s, ∑ x ∈ univ \ R, f (insert x R)) =
      ((s + 1 : ℕ) : ℝ) * ∑ U ∈ univ.powersetCard (s+1), f U := by
  calc
    _ = ∑ U ∈ univ.powersetCard (s+1), ∑ _x ∈ U, f U := by
      rw [sum_sigma', sum_sigma']
      refine sum_bij' (fun p _ => ⟨insert p.2 p.1, p.2⟩)
        (fun p _ => ⟨p.1.erase p.2, p.2⟩) ?_ ?_ ?_ ?_ (fun _ _ => rfl)
      · rintro ⟨R, x⟩ h
        obtain ⟨hR, hx⟩ := mem_sigma.mp h
        exact mem_sigma.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _,
          (card_insert_of_notMem (mem_sdiff.mp hx).2).trans
           (congrArg Nat.succ (mem_powersetCard.mp hR).2)⟩, mem_insert_self ..⟩
      · rintro ⟨U, x⟩ h
        obtain ⟨hU, hx⟩ := mem_sigma.mp h
        refine mem_sigma.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _, ?_⟩,
          mem_sdiff.mpr ⟨mem_univ _, notMem_erase x U⟩⟩
        change (U.erase x).card = s
        change x ∈ U at hx
        change U ∈ univ.powersetCard (s+1) at hU
        rw [card_erase_of_mem hx, (mem_powersetCard.mp hU).2, Nat.add_sub_cancel]
      · rintro ⟨R, x⟩ h
        have hx : x ∉ R := (mem_sdiff.mp (mem_sigma.mp h).2).2
        simp [erase_insert hx]
      · rintro ⟨U, x⟩ h
        have hx : x ∈ U := (mem_sigma.mp h).2
        simp [insert_erase hx]
    _ = _ := by
      rw [mul_sum]
      refine sum_congr rfl fun U hU => ?_
      rw [sum_const, nsmul_eq_mul, (mem_powersetCard.mp hU).2]

lemma step_count (s : ℕ) (f : Finset ι → ℝ) :
    (∑ R ∈ univ.powersetCard s, inc f R) =
      ((s + 1 : ℕ) : ℝ) * (∑ U ∈ univ.powersetCard (s+1), f U) -
      ((Fintype.card ι - s : ℕ) : ℝ) * (∑ R ∈ univ.powersetCard s, f R) := by
  rw [← marked_subsets, mul_sum, ← sum_sub_distrib]
  refine sum_congr rfl fun R hR => ?_
  unfold inc
  rw [← sum_sdiff (subset_univ R)]
  have hz : ∑ x ∈ R, (f (insert x R) - f R) = 0 := by
    refine sum_eq_zero fun x hx => ?_
    rw [insert_eq_of_mem hx, sub_self]
  rw [hz, add_zero, sum_sub_distrib, sum_const, nsmul_eq_mul,
    card_sdiff_of_subset (subset_univ R), card_univ, (mem_powersetCard.mp hR).2]

lemma level_inc (s : ℕ) (hs : s < Fintype.card ι) (f : Finset ι → ℝ) :
    level s (inc f) = ((Fintype.card ι - s : ℕ) : ℝ) *
      (level (s+1) f - level s f) := by
  simp only [level, expect_eq_sum_div_card, card_powersetCard, card_univ, step_count]
  rw [sub_div, mul_sub]
  congr 1
  · have h₁ : (0 : ℝ) < (Fintype.card ι).choose s := by
      exact_mod_cast Nat.choose_pos hs.le
    have h₂ : (0 : ℝ) < (Fintype.card ι).choose (s+1) := by
      exact_mod_cast Nat.choose_pos hs
    rw [← mul_div_assoc, div_eq_div_iff h₁.ne' h₂.ne']
    have h : (((Fintype.card ι).choose (s+1) : ℝ) * ((s + 1 : ℕ) : ℝ)) =
        ((Fintype.card ι).choose s : ℝ) * ((Fintype.card ι - s : ℕ) : ℝ) := by
      exact_mod_cast Nat.choose_succ_right_eq (Fintype.card ι) s
    linear_combination (∑ U ∈ univ.powersetCard (s+1), f U) * h
  · rw [mul_div_assoc]

lemma level_inc_nonneg (f : Finset ι → ℝ) (hf : ∀ R, 0 ≤ inc f R) (s : ℕ)
    (hs : s < Fintype.card ι) : 0 ≤ level (s+1) f - level s f := by
  have h : 0 ≤ level s (inc f) := expect_nonneg fun R _ => hf R
  rw [level_inc s hs] at h
  exact nonneg_of_mul_nonneg_right h (by exact_mod_cast Nat.sub_pos_of_lt hs)

lemma below_le (f : Finset ι → ℝ) (hf : ∀ R, 0 ≤ inc f R)
    (k : ℕ) (hk : 0 < k) (hkp : k ≤ Fintype.card ι) : below k f ≤ level k f := by
  refine expect_le (s := range k) ⟨0, mem_range.mpr hk⟩ fun s hs => ?_
  have hsk := (mem_range.mp hs).le
  clear hk hs
  induction k, hsk using Nat.le_induction with
  | base => exact le_rfl
  | succ n _ ih =>
    exact (ih (by omega)).trans
      (sub_nonneg.mp (level_inc_nonneg f hf n hkp))

lemma below_inc_le (f : Finset ι → ℝ) (hf : ∀ R, 0 ≤ f R)
    (hinc : ∀ R, 0 ≤ inc f R) (k : ℕ) (hkp : k ≤ Fintype.card ι) :
    below k (inc f) ≤ ((Fintype.card ι : ℝ) / k) * level k f := by
  rw [below, expect_eq_sum_div_card, card_range, div_mul_eq_mul_div]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  calc
    _ ≤ ∑ s ∈ range k, (Fintype.card ι : ℝ) * (level (s+1) f - level s f) := by
      refine sum_le_sum fun s hs => ?_
      have h := lt_of_lt_of_le (mem_range.mp hs) hkp
      rw [level_inc s h]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.sub_le (Fintype.card ι) s)
        (level_inc_nonneg f hinc s h)
    _ ≤ _ := by
      rw [← mul_sum, sum_range_sub (fun s => level s f)]
      exact mul_le_mul_of_nonneg_left
        (sub_le_self _ (show 0 ≤ level 0 f from expect_nonneg fun R _ => hf R)) (by positivity)

omit [DecidableEq ι] in
lemma sample_eq (k : ℕ) (f : Finset ι → Finset ι → ℝ) :
    sample ι k f = below k (fun R => below k (f R)) := by
  unfold sample below level
  refine expect_congr rfl fun s _ => ?_
  exact expect_comm ..

omit [DecidableEq ι] in
lemma sample_swap (k : ℕ) (f : Finset ι → Finset ι → ℝ) :
    sample ι k f = sample ι k (fun C R => f R C) := by
  unfold sample
  rw [expect_comm]
  refine expect_congr rfl fun t _ => expect_congr rfl fun s _ => ?_
  exact expect_comm ..

omit [DecidableEq ι] in
lemma below_mono (k : ℕ) {f g : Finset ι → ℝ} (h : ∀ R, f R ≤ g R) :
    below k f ≤ below k g :=
  expect_le_expect fun _ _ => expect_le_expect fun R _ => h R

omit [DecidableEq ι] in
lemma below_mul (k : ℕ) (f : Finset ι → ℝ) (a : ℝ) :
    below k (fun R => a * f R) = a * below k f := by
  simp only [below, level, mul_expect]

omit [DecidableEq ι] in
lemma level_mono (k : ℕ) {f g : Finset ι → ℝ} (h : ∀ R, f R ≤ g R) :
    level k f ≤ level k g :=
  expect_le_expect fun R _ => h R

lemma inc_level (k : ℕ) (f : Finset ι → Finset ι → ℝ) (R : Finset ι) :
    inc (fun S => level k (f S)) R =
      level k (fun C => inc (fun S => f S C) R) := by
  simp only [inc, level, expect_sum_comm, expect_sub_distrib]

end Littlewood.Layers
