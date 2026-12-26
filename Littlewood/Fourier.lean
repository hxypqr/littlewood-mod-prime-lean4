import Littlewood.FourierRank

/-! Real Gram determinants and the nontrivial Fourier mass. -/

noncomputable section
namespace Littlewood

open Matrix ZMod Finset
open scoped ComplexConjugate

variable {p : ℕ} [Fact p.Prime]

/-- Modulus of a Fourier coefficient with probability normalization. -/
def coeffSize (f : ZMod p → ℤ) (r : ZMod p) : ℝ :=
  ‖ZMod.dft (fun x => (f x : ℂ)) r‖ / (p : ℝ)

/-- Sum of the absolute values of all nontrivial normalized Fourier coefficients. -/
def fourierMass (f : ZMod p → ℤ) : ℝ :=
  ∑ r ∈ (Finset.univ.erase 0), coeffSize f r

theorem coeffSize_nonneg (f : ZMod p → ℤ) (r : ZMod p) : 0 ≤ coeffSize f r := by
  unfold coeffSize
  positivity

private lemma dft_reflect (f : ZMod p → ℤ) (r : ZMod p) :
    ZMod.dft (fun x => (f (-x) : ℂ)) r =
      conj (ZMod.dft (fun x => (f x : ℂ)) r) := by
  rw [ZMod.dft_comp_neg (fun x => (f x : ℂ))]
  simp only [ZMod.dft_apply, map_sum]
  refine Finset.sum_congr rfl ?_
  intro x _
  rw [smul_eq_mul, smul_eq_mul, map_mul, map_intCast, mul_neg, neg_neg,
    ZMod.stdAddChar_apply, ZMod.stdAddChar_apply, ← Circle.coe_inv_eq_conj,
    AddChar.map_neg_eq_inv, inv_inv]

private lemma diagonalize_gram (f : ZMod p → ℤ) (a : ℝ) :
    let g := fun x => (f x : ℂ)
    let T := Matrix.circulant g
    fourierMatrix p * (1 + (a : ℂ) • (T * Tᵀ)) =
      Matrix.diagonal (fun r => ((1 + a * ‖ZMod.dft g r‖ ^ 2 : ℝ) : ℂ)) * fourierMatrix p := by
  dsimp only
  rw [mul_add, Matrix.mul_one, Matrix.mul_smul, ← Matrix.mul_assoc, fourierMatrix_circulant,
    Matrix.mul_assoc, Matrix.transpose_circulant, fourierMatrix_circulant, ← Matrix.mul_assoc,
    Matrix.diagonal_mul_diagonal]
  ext r y
  rw [Matrix.add_apply, Matrix.smul_apply, Matrix.diagonal_mul, Matrix.diagonal_mul,
    smul_eq_mul, dft_reflect, Complex.mul_conj, Complex.normSq_eq_norm_sq,
    Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_one]
  ring

theorem gram_det_fourier (f : ZMod p → ℤ) (a : ℝ) :
    let T := (Matrix.circulant f).map (Int.cast : ℤ → ℝ)
    (1 + a • (T * Tᵀ) : Matrix _ _ ℝ).det =
      ∏ r, (1 + a * ‖ZMod.dft (fun x => (f x : ℂ)) r‖ ^ 2) := by
  intro T
  let g := fun x => (f x : ℂ)
  let U := Matrix.circulant g
  have hT : Complex.ofRealHom.mapMatrix T = U := by
    ext i j
    simp [T, U, g]
  have ht : Complex.ofRealHom.mapMatrix Tᵀ = Uᵀ := by
    ext i j
    simp [T, U, g]
  have hs : Complex.ofRealHom.mapMatrix (a • (T * Tᵀ)) =
      (a : ℂ) • Complex.ofRealHom.mapMatrix (T * Tᵀ) := by
    ext i j
    exact Complex.ofReal_mul a ((T * Tᵀ) i j)
  apply Complex.ofReal_injective
  change Complex.ofRealHom _ = Complex.ofRealHom _
  rw [RingHom.map_det, map_add, map_one, hs, map_mul, hT, ht, map_prod]
  have hd := congrArg Matrix.det (diagonalize_gram f a)
  rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal, mul_comm _ (fourierMatrix p).det] at hd
  exact mul_left_cancel₀ ((Matrix.isUnit_iff_isUnit_det _).mp
    (fourierMatrix_isUnit (p := p))).ne_zero hd

theorem log_gram_fourier (f : ZMod p → ℤ) (k : ℕ) :
    let T := (Matrix.circulant f).map (Int.cast : ℤ → ℝ)
    Real.log (1 + ((2 : ℝ)*k/p)^2 • (T * Tᵀ) : Matrix _ _ ℝ).det =
      ∑ r, Real.log (1 + (2 * coeffSize f r * (k : ℝ)) ^ 2) := by
  dsimp only
  rw [gram_det_fourier, Real.log_prod]
  · refine Finset.sum_congr rfl fun r _ => ?_
    unfold coeffSize
    congr 1
    ring
  · intros
    positivity

private lemma shift_coeff (f : ZMod p → ℤ) (c : ℤ) (r : ZMod p) (hr : r ≠ 0) :
    coeffSize (fun x => f x - c) r = coeffSize f r := by
  have h : (∑ x : ZMod p, stdAddChar (-(x*r))) = 0 := by
    simpa only [AddChar.mulShift_apply, neg_mul, mul_comm r] using
      AddChar.sum_eq_zero_of_ne_one (ZMod.isPrimitive_stdAddChar p (neg_ne_zero.mpr hr))
  simp only [coeffSize, ZMod.dft_apply, Int.cast_sub, smul_eq_mul, mul_sub,
    Finset.sum_sub_distrib, ← Finset.sum_mul, h, zero_mul, sub_zero]

theorem fourierMass_shift (f : ZMod p → ℤ) (c : ℤ) :
    fourierMass (fun x => f x - c) = fourierMass f := by
  exact Finset.sum_congr rfl fun r hr => shift_coeff f c r (Finset.mem_erase.mp hr).1

theorem center_coeff (f : ZMod p → ℤ) :
    ∃ c : ℤ, coeffSize (fun x => f x - c) 0 ≤ 1/2 := by
  let s := ∑ x, (f x : ℝ)
  let c := round (s / (p : ℝ))
  refine ⟨c, ?_⟩
  have hp : 0 < (p : ℝ) := by exact_mod_cast (Fact.out : p.Prime).pos
  have h : (∑ x : ZMod p, ((f x - c : ℤ) : ℂ)) = ((s - p * (c : ℝ) : ℝ) : ℂ) := by
    simp [s, Finset.sum_sub_distrib, ZMod.card]
  unfold coeffSize
  rw [ZMod.dft_apply_zero, h, Complex.norm_real, Real.norm_eq_abs,
    ← abs_of_pos hp, ← abs_div, abs_of_pos hp]
  have e : (s - p * (c : ℝ)) / (p : ℝ) = s / (p : ℝ) - c := by field_simp
  rw [e]
  exact abs_sub_round _

private lemma inversion_estimate (f : ZMod p → ℤ) (x : ZMod p) :
    ‖(f x : ℂ) - (p : ℂ)⁻¹ * ZMod.dft (fun z => (f z : ℂ)) 0‖ ≤ fourierMass f := by
  let g := fun z => (f z : ℂ)
  have h : (f x : ℂ) = (p : ℂ)⁻¹ * ∑ r : ZMod p, stdAddChar (r*x) * ZMod.dft g r := by
    have e := congrFun (ZMod.dft.symm_apply_apply g) x
    rw [ZMod.invDFT_apply] at e
    exact e.symm
  rw [h, ← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : ZMod p)), zero_mul,
      AddChar.map_zero_eq_one, one_mul, mul_add]
  change ‖_ + _ - (p : ℂ)⁻¹ * ZMod.dft g 0‖ ≤ _
  rw [add_sub_cancel_left, Finset.mul_sum]
  refine (norm_sum_le _ _).trans ?_
  apply Finset.sum_le_sum
  intro r _
  simp only [coeffSize, g, norm_mul, norm_inv, Complex.norm_natCast, stdAddChar_apply,
    Circle.norm_coe, one_mul, div_eq_mul_inv]
  exact le_of_eq (mul_comm _ _)

theorem half_le_fourierMass (f : ZMod p → ℤ) (hf : ∃ x y, f x ≠ f y) :
    1/2 ≤ fourierMass f := by
  obtain ⟨x,y,hxy⟩ := hf
  have h : (1 : ℝ) ≤ ‖(f x : ℂ) - (f y : ℂ)‖ := by
    rw [← Int.cast_sub, Complex.norm_intCast]
    exact_mod_cast Int.one_le_abs (sub_ne_zero.mpr hxy)
  let a := (p : ℂ)⁻¹ * ZMod.dft (fun z => (f z : ℂ)) 0
  have H : ‖(f x : ℂ) - (f y : ℂ)‖ ≤ fourierMass f + fourierMass f := by
    rw [← sub_sub_sub_cancel_right (f x : ℂ) (f y : ℂ) a]
    exact (norm_sub_le _ _).trans (add_le_add (inversion_estimate f x) (inversion_estimate f y))
  linarith

end Littlewood

