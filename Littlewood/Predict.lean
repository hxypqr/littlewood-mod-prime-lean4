import Littlewood.Basic

/-! The two rank increments and the mixed difference in Step 1 of Lemma A.2.
We choose interpolation coefficients separately for each good row and column.
Their product through the sampled block is the predictor. Only its restriction to
good pairs is used, where the interpolation coefficients do not affect the value. -/

noncomputable section
namespace Littlewood
open Matrix Module Submodule
open scoped Classical

variable {ι : Type} [DecidableEq ι]
variable (T : Matrix ι ι ℚ) (R C : Finset ι)

private def cutRow (T : Matrix ι ι ℚ) (C : Finset ι) (x : ι) : C → ℚ :=
  fun j => T x j

omit [DecidableEq ι] in
private lemma rk_rows :
    rk T R C = finrank ℚ (span ℚ (cutRow T C '' (↑R : Set ι))) := by
  rw [rk, Matrix.rank_eq_finrank_span_row, Set.image_eq_range]
  rfl

private lemma rk_rows_insert (x : ι) :
    rk T (insert x R) C =
      finrank ℚ (span ℚ (insert (cutRow T C x) (cutRow T C '' (↑R : Set ι)))) := by
  rw [rk_rows, Finset.coe_insert, Set.image_insert_eq]

private lemma rk_rows_bad (x : ι)
    (h : cutRow T C x ∉ span ℚ (cutRow T C '' (↑R : Set ι))) :
    rk T (insert x R) C = rk T R C + 1 := by
  rw [rk_rows_insert, rk_rows, span_insert, sup_comm]
  exact Submodule.finrank_sup_span_singleton h

private lemma goodRow_mem (x : ι) :
    goodRow T R C x ↔ cutRow T C x ∈ span ℚ (cutRow T C '' (↑R : Set ι)) := by
  constructor
  · intro h
    by_contra h'
    unfold goodRow at h
    have := rk_rows_bad T R C x h'
    omega
  · intro h
    rw [goodRow, rk_rows_insert, rk_rows, span_insert_eq_span h]

/-- Interpolation on all sampled columns characterizes a good row. -/
theorem goodRow_iff_coeff (x : ι) :
    goodRow T R C x ↔ ∃ u : R → ℚ, ∀ j ∈ C, ∑ i : R, u i * T i j = T x j := by
  rw [goodRow_mem, Set.image_eq_range]
  change cutRow T C x ∈ span ℚ (Set.range (fun i : R => cutRow T C i)) ↔ _
  rw [Submodule.mem_span_range_iff_exists_fun]
  constructor
  · rintro ⟨u, hu⟩
    refine ⟨u, fun j hj => ?_⟩
    have h := congrFun hu (⟨j, hj⟩ : C)
    simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, cutRow] using h
  · rintro ⟨u, hu⟩
    refine ⟨u, ?_⟩
    funext j
    simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, cutRow] using hu j j.prop

omit [DecidableEq ι] in
private lemma rk_transposed : rk Tᵀ C R = rk T R C := by
  rw [rk, rk, ← Matrix.transpose_submatrix, Matrix.rank_transpose]

private lemma goodCol_transposed (y : ι) :
    goodCol T R C y ↔ goodRow Tᵀ C R y := by
  rw [goodCol, goodRow, rk_transposed, rk_transposed]

/-- Interpolation on all sampled rows characterizes a good column. -/
theorem goodCol_iff_coeff (y : ι) :
    goodCol T R C y ↔ ∃ v : C → ℚ, ∀ i ∈ R, ∑ j : C, T i j * v j = T i y := by
  rw [goodCol_transposed, goodRow_iff_coeff]
  simp only [Matrix.transpose_apply, mul_comm]

theorem rk_insert_row (x : ι) :
    rk T (insert x R) C = rk T R C + if goodRow T R C x then 0 else 1 := by
  by_cases h : goodRow T R C x
  · rw [if_pos h, Nat.add_zero]
    exact h
  · rw [if_neg h]
    exact rk_rows_bad T R C x (mt (goodRow_mem T R C x).mpr h)

theorem rk_insert_col (y : ι) :
    rk T R (insert y C) = rk T R C + if goodCol T R C y then 0 else 1 := by
  simpa only [rk_transposed, ← goodCol_transposed] using rk_insert_row Tᵀ C R y

private def rowWeights : Matrix ι R ℚ := Matrix.of fun x =>
  if h : goodRow T R C x then ((goodRow_iff_coeff T R C x).mp h).choose else 0

private def colWeights : Matrix C ι ℚ := Matrix.of fun j y =>
  if h : goodCol T R C y then ((goodCol_iff_coeff T R C y).mp h).choose j else 0

private lemma rowWeights_eval {x : ι} (hx : goodRow T R C x) (j : C) :
    ∑ i : R, rowWeights T R C x i * T i j = T x j := by
  simp only [rowWeights, Matrix.of_apply, dif_pos hx]
  exact ((goodRow_iff_coeff T R C x).mp hx).choose_spec j j.prop

private lemma colWeights_eval {y : ι} (hy : goodCol T R C y) (i : R) :
    ∑ j : C, T i j * colWeights T R C j y = T i y := by
  simp only [colWeights, Matrix.of_apply, dif_pos hy]
  exact ((goodCol_iff_coeff T R C y).mp hy).choose_spec i i.prop

/-- Interpolation through the sampled block, with zero weights for bad indices. -/
def predM : Matrix ι ι ℚ :=
  rowWeights T R C * (T.submatrix (fun i : R => (i : ι)) (fun j : C => (j : ι))) *
    colWeights T R C

theorem predM_rank_le [Fintype ι] : (predM T R C).rank ≤ rk T R C :=
  (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_mul_le_right _ _)

private lemma predM_eval {x y : ι} (hx : goodRow T R C x) :
    predM T R C x y = ∑ j : C, T x j * colWeights T R C j y := by
  rw [predM, Matrix.mul_apply]
  apply Finset.sum_congr rfl
  intro j _
  rw [Matrix.mul_apply]
  exact congrArg (· * colWeights T R C j y) (rowWeights_eval T R C hx j)

/-- A valid representation on the original columns determines the good-pair prediction. -/
theorem predM_apply_of_coeff {x y : ι} (hy : goodCol T R C y) (u : R → ℚ)
    (hu : ∀ j ∈ C, ∑ i : R, u i * T i j = T x j) :
    predM T R C x y = ∑ i : R, u i * T i y := by
  rw [predM_eval T R C ((goodRow_iff_coeff T R C x).mpr ⟨u, hu⟩)]
  calc
    _ = ∑ j : C, ∑ i : R, u i * T i j * colWeights T R C j y := by
      apply Finset.sum_congr rfl
      intro j _
      rw [← Finset.sum_mul, hu j j.prop]
    _ = _ := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro i _
      simp_rw [mul_assoc, ← Finset.mul_sum, colWeights_eval T R C hy i]

private lemma goodRow_of_insert {x y : ι} (h : goodRow T R (insert y C) x) :
    goodRow T R C x := by
  obtain ⟨u, hu⟩ := (goodRow_iff_coeff T R (insert y C) x).mp h
  exact (goodRow_iff_coeff T R C x).mpr ⟨u, fun j hj => hu j (Finset.mem_insert_of_mem hj)⟩

private lemma goodCol_of_insert {x y : ι} (h : goodCol T (insert x R) C y) :
    goodCol T R C y := by
  obtain ⟨v, hv⟩ := (goodCol_iff_coeff T (insert x R) C y).mp h
  exact (goodCol_iff_coeff T R C y).mpr ⟨v, fun i hi => hv i (Finset.mem_insert_of_mem hi)⟩

/-- When the new column is good, the new row stays good precisely when the
interpolation predicts the new entry. -/
theorem goodRow_insert_iff {x y : ι} (hy : goodCol T R C y) :
    goodRow T R (insert y C) x ↔ goodRow T R C x ∧ predM T R C x y = T x y := by
  constructor
  · intro h
    obtain ⟨u, hu⟩ := (goodRow_iff_coeff T R (insert y C) x).mp h
    refine ⟨goodRow_of_insert T R C h, ?_⟩
    rw [predM_apply_of_coeff T R C hy u (fun j hj => hu j (Finset.mem_insert_of_mem hj))]
    exact hu y (Finset.mem_insert_self ..)
  · rintro ⟨hx, he⟩
    obtain ⟨u, hu⟩ := (goodRow_iff_coeff T R C x).mp hx
    refine (goodRow_iff_coeff T R (insert y C) x).mpr ⟨u, ?_⟩
    intro j hj
    rcases Finset.mem_insert.mp hj with rfl | hj
    · exact (predM_apply_of_coeff T R C hy u hu).symm.trans he
    · exact hu j hj

/-- The mixed difference detects a prediction error exactly on good pairs.
This holds also when a sampled index is inserted a second time. -/
theorem rk_insert_both (x y : ι) :
    rk T (insert x R) (insert y C) + rk T R C =
      rk T (insert x R) C + rk T R (insert y C) +
        if goodRow T R C x ∧ goodCol T R C y ∧ predM T R C x y ≠ T x y then 1 else 0 := by
  by_cases hx : goodRow T R C x
  · by_cases hy : goodCol T R C y
    · have he := goodRow_insert_iff T R C (x := x) hy
      rw [rk_insert_row T R (insert y C) x]
      by_cases hp : predM T R C x y = T x y
      · rw [if_pos (he.mpr ⟨hx, hp⟩), if_neg (fun h => h.2.2 hp)]
        unfold goodRow at hx
        omega
      · rw [if_neg (fun h => hp (he.mp h).2), if_pos ⟨hx, hy, hp⟩]
        unfold goodRow at hx
        omega
    · have hy' : ¬ goodCol T (insert x R) C y := mt (goodCol_of_insert T R C) hy
      rw [rk_insert_col T (insert x R) C y, rk_insert_col T R C y, if_neg hy', if_neg hy,
        if_neg (fun h => hy h.2.1)]
      unfold goodRow at hx
      omega
  · have hx' : ¬ goodRow T R (insert y C) x := mt (goodRow_of_insert T R C) hx
    rw [rk_insert_row T R (insert y C) x, rk_insert_row T R C x, if_neg hx', if_neg hx,
      if_neg (fun h => hx h.1)]
    omega

end Littlewood
