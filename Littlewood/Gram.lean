import Littlewood.GramUpper

/-! # From random rank to a logarithmic determinant bound

Apply the exponential Jensen inequality to the integer Gram determinant
bound and then use the two independent coordinate samples.
-/

namespace Littlewood
open Matrix Finset
open scoped Matrix BigOperators

private lemma gram_exp_average {α : Type*} (s : Finset α) (hs : s.Nonempty) (f : α → ℝ) :
    Real.exp (𝔼 i ∈ s, f i) ≤ 𝔼 i ∈ s, Real.exp (f i) := by
  let a := 𝔼 i ∈ s, f i
  calc
    _ = 𝔼 i ∈ s, (f i - a + 1) * Real.exp a := by
      rw [← expect_mul, expect_add_distrib, expect_sub_distrib, expect_const hs,
        expect_const hs]
      change Real.exp a = (a - a + 1) * Real.exp a
      ring
    _ ≤ _ := by
      refine expect_le_expect fun i _ => ?_
      calc
        _ ≤ Real.exp (f i - a) * Real.exp a :=
          mul_le_mul_of_nonneg_right (Real.add_one_le_exp _) (Real.exp_pos _).le
        _ = _ := by rw [← Real.exp_add, sub_add_cancel]

/-- The logarithmic Gram estimate for two independent uniform samples.
The rank is over the rationals, whereas the determinant is real. -/
theorem gram_log_rank_bound {ι : Type*} [Fintype ι] [DecidableEq ι]
    (T : Matrix ι ι ℤ) (k : ℕ) (hk : k ≤ Fintype.card ι) :
    Real.log 5 * (𝔼 R ∈ Finset.univ.powersetCard k, 𝔼 C ∈ Finset.univ.powersetCard k,
      (((T.submatrix (Subtype.val : R → ι) (Subtype.val : C → ι)).map
        (Int.cast : ℤ → ℚ)).rank : ℝ)) ≤
    Real.log ((1 + ((2 : ℝ) * k / Fintype.card ι)^2 •
      ((T.map (Int.cast : ℤ → ℝ)) * (T.map (Int.cast : ℤ → ℝ))ᵀ) : Matrix ι ι ℝ).det) := by
  let s := (univ : Finset ι).powersetCard k
  have hs : s.Nonempty := powersetCard_nonempty.mpr (by simpa using hk)
  let A := T.map (Int.cast : ℤ → ℝ)
  let f (R C : Finset ι) := Real.log 5 *
    (((T.submatrix (Subtype.val : R → ι) (Subtype.val : C → ι)).map
        (Int.cast : ℤ → ℚ)).rank : ℝ)
  simp_rw [mul_expect]
  change (𝔼 R ∈ s, 𝔼 C ∈ s, f R C) ≤ _
  suffices h : Real.exp (𝔼 R ∈ s, 𝔼 C ∈ s, f R C) ≤
      (1 + ((2 : ℝ) * k / Fintype.card ι)^2 • (A * Aᵀ)).det by
    simpa only [Real.log_exp] using Real.log_le_log (Real.exp_pos _) h
  refine le_trans (gram_exp_average s hs (fun R => 𝔼 C ∈ s, f R C)) ?_
  refine le_trans ?_ (Gram.two_samples A k hk)
  refine expect_le_expect fun R _ => ?_
  refine le_trans (gram_exp_average s hs (f R)) ?_
  refine expect_le_expect fun C _ => ?_
  unfold f
  rw [mul_comm, ← Real.log_pow, Real.exp_log (by positivity)]
  exact Gram.rank_lower (T.submatrix (Subtype.val : R → ι) (Subtype.val : C → ι))

end Littlewood
