import Mathlib

/-! # Inclusion probabilities for sampling without replacement -/

namespace Littlewood.Gram
open Finset
open scoped BigOperators

/-- Compare binomial coefficients one factor at a time. -/
lemma choose_compare {s k n : ℕ} (hsk : s ≤ k) (hkn : k ≤ n) :
    k.choose s * n ^ s ≤ n.choose s * k ^ s := by
  induction s with
  | zero => simp
  | succ s ih =>
    have hs : s ≤ k := by omega
    have h : (k - s) * n ≤ (n - s) * k := by
      rw [Nat.sub_mul, Nat.sub_mul, Nat.mul_comm k n]
      exact Nat.sub_le_sub_left (Nat.mul_le_mul_left s hkn) _
    apply Nat.le_of_mul_le_mul_right _ (Nat.succ_pos s)
    calc
      k.choose (s+1) * n^(s+1) * (s+1)
          = (k.choose s * n^s) * ((k-s) * n) := by
            rw [pow_succ]
            linear_combination (norm := ring) n^s * n * Nat.choose_succ_right_eq k s
      _ ≤ (n.choose s * k^s) * ((n-s) * k) := Nat.mul_le_mul (ih hs) h
      _ = n.choose (s+1) * k^(s+1) * (s+1) := by
            rw [pow_succ]
            symm
            linear_combination (norm := ring) k^s * k * Nat.choose_succ_right_eq n s

lemma choose_ratio {s k n : ℕ} (hsk : s ≤ k) (hkn : k ≤ n) :
    ((n - s).choose (k - s) : ℝ) / n.choose k ≤ ((k : ℝ) / n)^s := by
  by_cases hn : n = 0
  · have hk : k = 0 := by omega
    have hs : s = 0 := by omega
    simp [hn, hk, hs]
  have hn' : 0 < (n : ℝ) := by positivity
  have hc : 0 < (n.choose k : ℝ) := by exact_mod_cast Nat.choose_pos hkn
  rw [div_pow, div_le_div_iff₀ hc (pow_pos hn' s)]
  suffices (n - s).choose (k - s) * n^s ≤ k^s * n.choose k by exact_mod_cast this
  apply Nat.le_of_mul_le_mul_left _ (Nat.choose_pos (hsk.trans hkn))
  rw [← Nat.mul_assoc, ← Nat.choose_mul hsk, Nat.mul_assoc]
  exact (Nat.mul_le_mul_left _ (choose_compare hsk hkn)).trans_eq (by ring)

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

lemma count_supersets (S : Finset ι) (k : ℕ) :
    ((univ.powersetCard k).filter (fun R : Finset ι => S ⊆ R)).card ≤
      (Fintype.card ι - S.card).choose (k - S.card) := by
  have h := card_powersetCard (k - S.card) (univ \ S)
  rw [card_sdiff_of_subset (subset_univ _), card_univ] at h
  rw [← h]
  apply card_le_card_of_injOn (fun R => R \ S)
  · intro R hR
    obtain ⟨hRk, hSR⟩ := mem_filter.mp hR
    refine mem_powersetCard.mpr ⟨?_, ?_⟩
    · intro i hi
      exact mem_sdiff.mpr ⟨mem_univ _, (mem_sdiff.mp hi).2⟩
    · rw [card_sdiff_of_subset hSR, (mem_powersetCard.mp hRk).2]
  · intro R hR T hT heq
    have hh := congrArg (fun U : Finset ι => U ∪ S) heq
    simpa only [sdiff_union_of_subset (mem_filter.mp hR).2,
      sdiff_union_of_subset (mem_filter.mp hT).2] using hh

/-- A prescribed set of s points survives a uniform k-subset sample with
probability at most (k/n)^s. The empty universe is allowed. -/
lemma inclusion_bound (S : Finset ι) (k : ℕ) (hk : k ≤ Fintype.card ι) :
    (𝔼 R ∈ univ.powersetCard k, if S ⊆ R then (1 : ℝ) else 0) ≤
      ((k : ℝ) / Fintype.card ι)^S.card := by
  rw [expect_eq_sum_div_card, sum_boole, card_powersetCard, card_univ]
  by_cases hs : S.card ≤ k
  · refine le_trans ?_ (choose_ratio hs hk)
    exact div_le_div_of_nonneg_right (by exact_mod_cast count_supersets S k) (by positivity)
  · have he : ((univ.powersetCard k).filter (fun R : Finset ι => S ⊆ R)) = ∅ := by
      rw [eq_empty_iff_forall_notMem]
      intro R hR
      obtain ⟨hRk, hSR⟩ := mem_filter.mp hR
      exact hs ((card_le_card hSR).trans_eq (mem_powersetCard.mp hRk).2)
    rw [he, card_empty, Nat.cast_zero, zero_div]
    positivity

end Littlewood.Gram
