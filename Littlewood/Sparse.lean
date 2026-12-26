import Littlewood.Predict

/-! Deterministic rank and matching estimates for Step 2 of Lemma A.2.
At each step, remove the columns supporting a sparsest row, and the corresponding
rows. This removes at least the square of the row degree in nonzero entries and
drops rank by at least one. -/

noncomputable section
namespace Littlewood
open Finset Matrix Module
open scoped Classical

private lemma matching_arith {a s r : ℕ} (d : ℕ) (h : a ^ 2 ≤ s * r) :
    (a + d) ^ 2 ≤ (s + d ^ 2) * (r + 1) := by
  have hcross : 2 * a * d ≤ s + d ^ 2 * r := by
    rcases r.eq_zero_or_pos with h0 | hpos
    · rw [h0, mul_zero] at h
      have ha : a = 0 := by nlinarith
      simp [ha]
    · apply Nat.le_of_mul_le_mul_left _ hpos
      have h' : (a : ℤ) ^ 2 ≤ (s : ℤ) * r := by exact_mod_cast h
      zify
      nlinarith [sq_nonneg ((a : ℤ) - (d : ℤ) * r)]
  nlinarith

variable {ι : Type} [DecidableEq ι] (M : Matrix ι ι ℚ)

omit [DecidableEq ι] in
private lemma diagRank_mono {A B : Finset ι} (h : A ⊆ B) : rk M A A ≤ rk M B B := by
  let e : A → B := fun a => ⟨a.val, h a.prop⟩
  exact (M.submatrix (fun i : B => (i : ι)) (fun j : B => (j : ι))).rank_submatrix_le e e

private lemma diagRank_drop (A : Finset ι) {i : ι} (hi : M i i ≠ 0)
    (hz : ∀ j ∈ A, M i j = 0) :
    rk M A A + 1 ≤ rk M (insert i A) (insert i A) := by
  have bad : ¬goodCol M (insert i A) A i := by
    intro h
    obtain ⟨v, hv⟩ := (goodCol_iff_coeff M (insert i A) A i).mp h
    apply hi
    rw [← hv i (mem_insert_self ..)]
    exact sum_eq_zero fun j _ => by rw [hz j j.prop, zero_mul]
  rw [rk_insert_col, if_neg bad, rk_insert_row]
  omega

private lemma sq_le_support_rank (A : Finset ι) (h : ∀ i ∈ A, M i i ≠ 0) :
    A.card ^ 2 ≤ (∑ i ∈ A, (A.filter fun j => M i j ≠ 0).card) * rk M A A := by
  induction A using Finset.strongInductionOn with
  | _ A ih =>
    rcases A.eq_empty_or_nonempty with rfl | ne
    · simp
    let row := fun (B : Finset ι) (i : ι) => B.filter fun j => M i j ≠ 0
    obtain ⟨i, hi, hmin⟩ := A.exists_min_image (fun i => (row A i).card) ne
    let D := row A i
    let B := A \ D
    have hd : D ⊆ A := filter_subset _ _
    have hdi : i ∈ D := mem_filter.mpr ⟨hi, h i hi⟩
    have hba : B ⊂ A := sdiff_ssubset hd ⟨i, hdi⟩
    have hb : B ⊆ A := hba.1
    have hzero : ∀ j ∈ B, M i j = 0 := by
      intro j hj
      by_contra hv
      exact (mem_sdiff.mp hj).2 (mem_filter.mpr ⟨hb hj, hv⟩)
    have hrank : rk M B B + 1 ≤ rk M A A :=
      (diagRank_drop M B (h i hi) hzero).trans (diagRank_mono M (insert_subset hi hb))
    have hsupp : (∑ j ∈ B, (row B j).card) + D.card ^ 2 ≤ ∑ j ∈ A, (row A j).card := by
      rw [← Finset.sum_sdiff hd]
      apply Nat.add_le_add
      · exact sum_le_sum fun j _ => card_le_card (filter_subset_filter _ hb)
      · calc
          D.card ^ 2 = ∑ _j ∈ D, D.card := by simp [sq]
          _ ≤ _ := sum_le_sum fun j hj => hmin j (hd hj)
    have ih' := ih B hba (fun j hj => h j (hb hj))
    have hc : B.card + D.card = A.card := card_sdiff_add_card_eq_card hd
    rw [← hc]
    exact (matching_arith D.card ih').trans (Nat.mul_le_mul hsupp hrank)

variable [Fintype ι]

/-- A matching of nonzero entries is bounded by the support size times rank. -/
theorem matching_sq_le (D : Matrix ι ι ℚ) (s : Finset (ι × ι))
    (hrow : Set.InjOn Prod.fst (s : Set (ι × ι))) (hcol : Set.InjOn Prod.snd (s : Set (ι × ι)))
    (hnz : ∀ z ∈ s, D z.1 z.2 ≠ 0) :
    s.card ^ 2 ≤ (Finset.univ.filter fun z : ι × ι => D z.1 z.2 ≠ 0).card * D.rank := by
  let N := D.submatrix (Prod.fst : ι × ι → ι) (Prod.snd : ι × ι → ι)
  refine (sq_le_support_rank N s hnz).trans (Nat.mul_le_mul ?_ ?_)
  · let S := (s ×ˢ s).filter fun z => N z.1 z.2 ≠ 0
    have hs : (∑ i ∈ s, (s.filter fun j => N i j ≠ 0).card) = S.card := by
      simp only [S, Finset.card_filter, Finset.sum_product]
    rw [hs]
    refine Finset.card_le_card_of_injOn (fun z => (z.1.1, z.2.2)) ?_ ?_
    · intro z hz
      exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hz).2⟩
    · intro z hz w hw he
      have h1 := mem_product.mp (mem_filter.mp hz).1
      have h2 := mem_product.mp (mem_filter.mp hw).1
      have heq := Prod.mk.inj he
      exact Prod.ext (hrow h1.1 h2.1 heq.1) (hcol h1.2 h2.2 heq.2)
  · exact D.rank_submatrix_le (fun i : s => i.val.1) (fun j : s => j.val.2)

/-- In a nonsingular minor of order rank, a nonzero term of the determinant
gives a matching of that order in the original matrix. -/
theorem exists_rank_matching (A : Matrix ι ι ℚ) :
    ∃ s : Finset (ι × ι), s.card = A.rank ∧ Set.InjOn Prod.fst (s : Set (ι × ι)) ∧
      Set.InjOn Prod.snd (s : Set (ι × ι)) ∧ ∀ z ∈ s, A z.1 z.2 ≠ 0 := by
  obtain ⟨κ, r, hr, hs, hl⟩ := exists_linearIndependent' ℚ A.row
  letI := Fintype.ofInjective r hr
  let B := A.submatrix r id
  have he : B.rank = A.rank := by
    rw [rank_eq_finrank_span_row, rank_eq_finrank_span_row]
    exact congrArg (fun V : Submodule ℚ (ι → ℚ) => finrank ℚ V) hs
  have hb : B.rank = Fintype.card κ := LinearIndependent.rank_matrix (M := B) hl
  obtain ⟨ν, c, hc, hs', hl'⟩ := exists_linearIndependent' ℚ B.col
  letI := Fintype.ofInjective c hc
  let N := B.submatrix id c
  have he' : N.rank = B.rank := by
    rw [rank_eq_finrank_span_cols, rank_eq_finrank_span_cols]
    exact congrArg (fun V : Submodule ℚ (κ → ℚ) => finrank ℚ V) hs'
  have hn : N.rank = Fintype.card ν := by
    rw [← Matrix.rank_transpose]
    exact LinearIndependent.rank_matrix (M := Nᵀ) hl'
  let e : κ ≃ ν := Fintype.equivOfCardEq (hb.symm.trans (he'.symm.trans hn))
  let K := A.submatrix r (c ∘ e)
  have hli : LinearIndependent ℚ K.col := hl'.comp e e.injective
  have hdet : K.det ≠ 0 :=
    ((Matrix.isUnit_iff_isUnit_det K).mp (Matrix.linearIndependent_cols_iff_isUnit.mp hli)).ne_zero
  rw [Matrix.det_apply'] at hdet
  obtain ⟨σ, _, hp⟩ := exists_ne_zero_of_sum_ne_zero hdet
  have hw : ∀ i, K (σ i) i ≠ 0 :=
    fun i => (Finset.prod_ne_zero_iff.mp (right_ne_zero_of_mul hp)) i (mem_univ i)
  let f : κ → ι × ι := fun i => (r (σ i), c (e i))
  have hf : Function.Injective f :=
    fun _ _ hh => σ.injective (hr (congrArg Prod.fst hh))
  refine ⟨univ.image f, ?_, ?_, ?_, ?_⟩
  · rw [card_image_of_injective _ hf, card_univ, ← hb, he]
  · intro x hx y hy heq
    obtain ⟨i, _, rfl⟩ := mem_image.mp hx
    obtain ⟨j, _, rfl⟩ := mem_image.mp hy
    exact congrArg f (σ.injective (hr heq))
  · intro x hx y hy heq
    obtain ⟨i, _, rfl⟩ := mem_image.mp hx
    obtain ⟨j, _, rfl⟩ := mem_image.mp hy
    exact congrArg f (e.injective (hc heq))
  · intro z hz
    obtain ⟨i, _, rfl⟩ := mem_image.mp hz
    exact hw i

/-- Zero entries outside a prescribed rectangle. -/
def mask (A : Matrix ι ι ℚ) (R C : Finset ι) : Matrix ι ι ℚ :=
  Matrix.of fun i j => if i ∈ R ∧ j ∈ C then A i j else 0

private def selectDiag (R : Finset ι) : Matrix ι ι ℚ :=
  Matrix.diagonal fun i => if i ∈ R then 1 else 0

private lemma selectDiag_rank (R : Finset ι) : (selectDiag R).rank = R.card := by
  rw [selectDiag, Matrix.rank_diagonal, Fintype.card_subtype]
  congr 1
  ext i
  by_cases hi : i ∈ R <;> simp [hi]

private lemma mask_eq (A : Matrix ι ι ℚ) (R C : Finset ι) :
    mask A R C = selectDiag R * A * selectDiag C := by
  ext i j
  by_cases hi : i ∈ R <;> by_cases hj : j ∈ C <;>
    simp [mask, selectDiag, Matrix.mul_diagonal, Matrix.diagonal_mul, hi, hj]

omit [DecidableEq ι] in
private lemma matrix_rank_add_le (A B : Matrix ι ι ℚ) :
    (A + B).rank ≤ A.rank + B.rank := by
  rw [Matrix.rank, Matrix.mulVecLin_add]
  exact (Submodule.finrank_mono (LinearMap.range_add_le _ _)).trans
    (Submodule.finrank_add_le_finrank_add_finrank _ _)

private lemma matrix_rank_sub_le (A B : Matrix ι ι ℚ) :
    (A - B).rank ≤ A.rank + B.rank := by
  have h : (-B).rank ≤ B.rank := by
    simpa using Matrix.rank_mul_le_right (-1 : Matrix ι ι ℚ) B
  rw [sub_eq_add_neg]
  exact (matrix_rank_add_le _ _).trans (Nat.add_le_add_left h _)

theorem mask_sub_rank_le (A P : Matrix ι ι ℚ) (R C : Finset ι) :
    (mask (A - P) R C).rank ≤ A.rank + P.rank := by
  rw [mask_eq]
  exact (Matrix.rank_mul_le_left _ _).trans
    ((Matrix.rank_mul_le_right _ _).trans (matrix_rank_sub_le A P))

/-- Removing a row or a column loses at most one unit of rank. -/
theorem rank_le_mask_sub (A P : Matrix ι ι ℚ) (R C : Finset ι) :
    A.rank ≤ (mask (A - P) R C).rank + P.rank + Rᶜ.card + Cᶜ.card := by
  let X := selectDiag Rᶜ * (A - P)
  let Y := selectDiag R * (A - P) * selectDiag Cᶜ
  let D := mask (A - P) R C
  have hX : X.rank ≤ Rᶜ.card :=
    (Matrix.rank_mul_le_left _ _).trans_eq (selectDiag_rank _)
  have hY : Y.rank ≤ Cᶜ.card :=
    (Matrix.rank_mul_le_right _ _).trans_eq (selectDiag_rank _)
  have he : A = D + P + X + Y := by
    ext i j
    by_cases hi : i ∈ R <;> by_cases hj : j ∈ C <;>
      simp [D, X, Y, mask, selectDiag, Matrix.mul_diagonal, Matrix.diagonal_mul, hi, hj]
  calc
    A.rank = (D + P + X + Y).rank := congrArg Matrix.rank he
    _ ≤ _ := by
      have h1 := matrix_rank_add_le D P
      have h2 := matrix_rank_add_le (D + P) X
      have h3 := matrix_rank_add_le (D + P + X) Y
      change _ ≤ D.rank + P.rank + Rᶜ.card + Cᶜ.card
      omega

end Littlewood
