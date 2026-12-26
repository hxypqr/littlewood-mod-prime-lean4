import Mathlib

/-! The prime cyclotomic obstruction and the kernel of a rational circulant. -/

noncomputable section
namespace Littlewood

open Matrix ZMod Polynomial

variable {p : ℕ} [Fact p.Prime]

/-- Matrix for the unnormalised discrete Fourier transform. -/
def fourierMatrix (p : ℕ) [NeZero p] : Matrix (ZMod p) (ZMod p) ℂ :=
  Matrix.of fun r x => stdAddChar (-(x*r))

theorem fourierMatrix_mulVec (v : ZMod p → ℂ) :
    fourierMatrix p *ᵥ v = ZMod.dft v := by
  ext r : 1
  simp only [Matrix.mulVec, dotProduct, fourierMatrix, Matrix.of_apply,
    ZMod.dft_apply, smul_eq_mul]

theorem fourierMatrix_isUnit : IsUnit (fourierMatrix p) := by
  apply Matrix.mulVec_injective_iff_isUnit.mp
  intro x y h
  rw [fourierMatrix_mulVec, fourierMatrix_mulVec] at h
  exact ZMod.dft.injective h

theorem fourierMatrix_circulant (g : ZMod p → ℂ) :
    fourierMatrix p * Matrix.circulant g =
      Matrix.diagonal (ZMod.dft g) * fourierMatrix p := by
  ext r y
  rw [Matrix.diagonal_mul, Matrix.mul_apply, ZMod.dft_apply, Finset.sum_mul]
  refine Fintype.sum_equiv (Equiv.subRight y) _ _ ?_
  intro x
  simp only [Matrix.circulant_apply, fourierMatrix, Matrix.of_apply, Equiv.subRight_apply,
    smul_eq_mul]
  have h : -(x*r) = -((x-y)*r) + -(y*r) := by ring
  rw [h, AddChar.map_add_eq_mul]
  ring

private lemma primitive_char (r : ZMod p) (hr : r ≠ 0) :
    IsPrimitiveRoot (stdAddChar r) p := by
  rw [IsPrimitiveRoot.iff_def]
  constructor
  · rw [← AddChar.map_nsmul_eq_pow, nsmul_eq_mul, ZMod.natCast_self, zero_mul,
      AddChar.map_zero_eq_one]
  · intro n h
    rw [← AddChar.map_nsmul_eq_pow, nsmul_eq_mul, ← AddChar.map_zero_eq_one (stdAddChar (N := p))] at h
    exact (ZMod.natCast_eq_zero_iff n p).mp ((mul_eq_zero.mp
      (ZMod.injective_stdAddChar h)).resolve_right hr)

private def ratPoly (g : ZMod p → ℚ) : ℚ[X] :=
  ∑ x : ZMod p, C (g x) * X ^ x.val

private lemma aeval_ratPoly (g : ZMod p → ℚ) (r : ZMod p) :
    aeval (stdAddChar (-r)) (ratPoly g) =
      ZMod.dft (fun x => (g x : ℂ)) r := by
  simp only [ratPoly, map_sum, map_mul, aeval_C, aeval_X, map_pow, ZMod.dft_apply, smul_eq_mul]
  apply Finset.sum_congr rfl
  intro x _
  rw [← AddChar.map_nsmul_eq_pow, nsmul_eq_mul, ZMod.natCast_zmod_val, mul_neg,
    mul_comm]
  rfl

private lemma const_of_dft_vanish {v : ZMod p → ℂ}
    (hv : ∀ r : ZMod p, r ≠ 0 → ZMod.dft v r = 0) (x y : ZMod p) : v x = v y := by
  have H (z : ZMod p) : v z = (p : ℂ)⁻¹ • ZMod.dft v 0 := by
    calc
      v z = (ZMod.dft.symm (ZMod.dft v)) z := by rw [LinearEquiv.symm_apply_apply]
      _ = _ := by
        rw [ZMod.invDFT_apply, Finset.sum_eq_single 0]
        · rw [zero_mul, AddChar.map_zero_eq_one, one_smul]
        · intro i _ hi
          rw [hv i hi, smul_zero]
        · simp
  exact (H x).trans (H y).symm

/-- Nonzero frequencies of a nonconstant rational function on a prime cycle never vanish. -/
theorem rat_dft_ne_zero (g : ZMod p → ℚ) (hg : ∃ x y, g x ≠ g y)
    (r : ZMod p) (hr : r ≠ 0) : ZMod.dft (fun x => (g x : ℂ)) r ≠ 0 := by
  intro h
  rw [← aeval_ratPoly] at h
  have hi := cyclotomic.irreducible_rat (Fact.out : p.Prime).pos
  have hd := minpoly.dvd ℚ _ h
  rw [← (primitive_char (-r) (neg_ne_zero.mpr hr)).minpoly_eq_cyclotomic_of_irreducible hi] at hd
  obtain ⟨x,y,hxy⟩ := hg
  apply hxy
  have hv : ∀ s : ZMod p, s ≠ 0 → ZMod.dft (fun a => (g a : ℂ)) s = 0 := by
    intro s hs
    obtain ⟨Q,hQ⟩ := hd
    rw [← aeval_ratPoly, hQ, map_mul,
      (primitive_char (-s) (neg_ne_zero.mpr hs)).minpoly_eq_cyclotomic_of_irreducible hi,
      minpoly.aeval, zero_mul]
  exact_mod_cast const_of_dft_vanish hv x y

theorem circulant_ker_const (g : ZMod p → ℚ) (hg : ∃ x y, g x ≠ g y)
    (v : ZMod p → ℚ) (hv : (Matrix.circulant g).mulVec v = 0)
    (x y : ZMod p) : v x = v y := by
  let G := fun x => (g x : ℂ)
  let V := fun x => (v x : ℂ)
  have hm : (Matrix.circulant G).mulVec V = 0 := by
    ext i : 1
    have h := congrFun hv i
    simp only [G, V, mulVec, dotProduct, circulant_apply, Pi.zero_apply] at h ⊢
    exact_mod_cast h
  have h := congrArg ((fourierMatrix p).mulVec) hm
  rw [Matrix.mulVec_mulVec, fourierMatrix_circulant, ← Matrix.mulVec_mulVec,
    fourierMatrix_mulVec, Matrix.mulVec_zero] at h
  have hz : ∀ r : ZMod p, r ≠ 0 → ZMod.dft V r = 0 := by
    intro r hr
    have h' := congrFun h r
    rw [Matrix.mulVec_diagonal, Pi.zero_apply] at h'
    exact (mul_eq_zero.mp h').resolve_left (rat_dft_ne_zero g hg r hr)
  have He := const_of_dft_vanish hz x y
  dsimp [V] at He
  exact_mod_cast He

theorem circulant_rank_lower (g : ZMod p → ℚ) (hg : ∃ x y, g x ≠ g y) :
    p - 1 ≤ (Matrix.circulant g).rank := by
  let T := (Matrix.circulant g).mulVecLin
  let e : LinearMap.ker T →ₗ[ℚ] ℚ :=
    (LinearMap.proj 0).comp (LinearMap.ker T).subtype
  have hi : Function.Injective e := by
    intro x y h
    change x.val 0 = y.val 0 at h
    apply Subtype.ext
    funext z
    exact (circulant_ker_const g hg x.val x.property z 0).trans
      (h.trans (circulant_ker_const g hg y.val y.property 0 z))
  have hk := LinearMap.finrank_le_finrank_of_injective hi
  rw [Module.finrank_self] at hk
  have he := T.finrank_range_add_finrank_ker
  rw [Module.finrank_pi, ZMod.card] at he
  change p - 1 ≤ Module.finrank ℚ (LinearMap.range T)
  omega

end Littlewood

