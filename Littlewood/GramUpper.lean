import Littlewood.GramCore
import Littlewood.GramSample

/-! # Sampling the two coordinates of a Gram determinant

Apply the principal-minor expansion to each row sample. Interchanging
the rectangular factors then permits the same argument on the columns.
-/

namespace Littlewood.Gram
open Matrix Finset
open scoped Matrix BigOperators

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

lemma det_expand_restrict (A : Matrix ι ι ℝ) (t : ℝ) (R : Finset ι) :
    (1 + t • A.submatrix (Subtype.val : R → ι) (Subtype.val : R → ι)).det =
      ∑ S : Finset ι, (if S ⊆ R then (1 : ℝ) else 0) *
        (t ^ S.card * (A.submatrix (Subtype.val : S → ι) (Subtype.val : S → ι)).det) := by
  rw [det_expand]
  simp only [ite_mul, one_mul, zero_mul, ← sum_filter]
  let e : R ↪ ι := ⟨Subtype.val, Subtype.val_injective⟩
  refine sum_bij (fun S _ => S.map e) ?_ ?_ ?_ ?_
  · intro S _
    refine mem_filter.mpr ⟨mem_univ _, ?_⟩
    intro x hx
    obtain ⟨i, _, rfl⟩ := mem_map.mp hx
    exact i.property
  · exact fun S _ T _ h => map_injective e h
  · intro S hS
    refine ⟨S.subtype (· ∈ R), mem_univ _, ?_⟩
    ext i
    constructor
    · intro hi
      obtain ⟨a, ha, rfl⟩ := mem_map.mp hi
      exact mem_subtype.mp ha
    · intro hi
      exact mem_map.mpr ⟨⟨i, (mem_filter.mp hS).2 hi⟩, mem_subtype.mpr hi, rfl⟩
  · intro S _
    let f : S → S.map e := fun i => ⟨e i.val, mem_map.mpr ⟨i.val, i.property, rfl⟩⟩
    have hf : Function.Bijective f := by
      constructor
      · exact fun i j h => Subtype.ext (e.injective (congrArg (Subtype.val : S.map e → ι) h))
      · rintro ⟨i, hi⟩
        obtain ⟨j, hj, rfl⟩ := mem_map.mp hi
        exact ⟨⟨j, hj⟩, rfl⟩
    rw [card_map]
    exact congrArg (t ^ S.card * ·) (det_submatrix_equiv_self (Equiv.ofBijective f hf)
      (A.submatrix (Subtype.val : S.map e → ι) (Subtype.val : S.map e → ι)))

lemma sample_psd (A : Matrix ι ι ℝ) (hA : A.PosSemidef) (t : ℝ) (ht : 0 ≤ t)
    (k : ℕ) (hk : k ≤ Fintype.card ι) :
    (𝔼 R ∈ univ.powersetCard k,
      (1 + t • A.submatrix (Subtype.val : R → ι) (Subtype.val : R → ι)).det) ≤
      (1 + (((k : ℝ) / Fintype.card ι) * t) • A).det := by
  simp_rw [det_expand_restrict]
  rw [expect_sum_comm, det_expand]
  refine sum_le_sum fun S _ => ?_
  rw [← expect_mul, mul_pow, mul_assoc]
  exact mul_le_mul_of_nonneg_right (inclusion_bound S k hk)
    (mul_nonneg (pow_nonneg ht _) (hA.submatrix _).det_nonneg)

omit [DecidableEq κ] in
lemma sample_rows (A : Matrix ι κ ℝ) (t : ℝ) (ht : 0 ≤ t)
    (k : ℕ) (hk : k ≤ Fintype.card ι) :
    (𝔼 R ∈ univ.powersetCard k,
      (1 + t • ((A.submatrix (Subtype.val : R → ι) id) *
        (A.submatrix (Subtype.val : R → ι) id)ᵀ)).det) ≤
      (1 + (((k : ℝ) / Fintype.card ι) * t) • (A * Aᵀ)).det := by
  have h := sample_psd (A * Aᵀ) (gram_psd A) t ht k hk
  simp_rw [Matrix.submatrix_mul A Aᵀ _ id _ Function.bijective_id] at h
  exact h

lemma gram_swap (A : Matrix ι κ ℝ) (t : ℝ) :
    (1 + t • (A * Aᵀ)).det = (1 + t • (Aᵀ * A)).det := by
  rw [← Matrix.smul_mul, det_one_add_mul_comm, Matrix.mul_smul]

lemma two_samples (A : Matrix ι ι ℝ) (k : ℕ) (hk : k ≤ Fintype.card ι) :
    (𝔼 R ∈ univ.powersetCard k, 𝔼 C ∈ univ.powersetCard k,
       (1 + (4 : ℝ) • ((A.submatrix (Subtype.val : R → ι) (Subtype.val : C → ι)) *
        (A.submatrix (Subtype.val : R → ι) (Subtype.val : C → ι))ᵀ)).det) ≤
      (1 + ((2 : ℝ) * k / Fintype.card ι)^2 • (A * Aᵀ)).det := by
  let q := (k : ℝ) / Fintype.card ι
  rw [expect_comm]
  calc
    _ ≤ 𝔼 C ∈ univ.powersetCard k,
        (1 + (q * 4) • ((Aᵀ.submatrix (Subtype.val : C → ι) id) *
          (Aᵀ.submatrix (Subtype.val : C → ι) id)ᵀ)).det := by
      refine expect_le_expect fun C _ => ?_
      have h := sample_rows (A.submatrix id (Subtype.val : C → ι)) 4 (by norm_num) k hk
      rw [gram_swap (A.submatrix id (Subtype.val : C → ι))] at h
      exact h
    _ ≤ (1 + (q * (q * 4)) • (Aᵀ * Aᵀᵀ)).det :=
      sample_rows Aᵀ (q * 4) (by unfold q; positivity) k hk
    _ = _ := by
      rw [transpose_transpose, ← gram_swap]
      have ht : q * (q * 4) = ((2 : ℝ) * k / Fintype.card ι)^2 := by unfold q; ring
      rw [ht]

end Littlewood.Gram
