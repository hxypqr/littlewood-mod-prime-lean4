import Littlewood.FourierRank
import Littlewood.SampleDef
import Littlewood.GramCore
import Littlewood.GramSample

/-! Elementary lower bounds for the mean rank of a square sample. -/
noncomputable section
namespace Littlewood

open Matrix Finset
open scoped BigOperators
variable {p : ℕ} [Fact p.Prime]

private lemma nonempty_blocks {k : ℕ} (hk : k ≤ p) :
    ((Finset.univ : Finset (ZMod p)).powersetCard k).Nonempty :=
  Finset.powersetCard_nonempty.mpr (by rwa [Finset.card_univ, ZMod.card])

/-- Lower bound for the expected size of the intersection with a fixed set.
Apply the singleton inclusion estimate to its complement. -/
private lemma inter_lower {k : ℕ} (hkp : k ≤ p) (S : Finset (ZMod p)) :
    (S.card : ℝ) * k / p ≤
      𝔼 R ∈ Finset.univ.powersetCard k, ((R ∩ S).card : ℝ) := by
  let B := (Finset.univ : Finset (ZMod p)).powersetCard k
  have hp : 0 < (p : ℝ) := by exact_mod_cast (Fact.out : p.Prime).pos
  have hub : (𝔼 R ∈ B, ((R \ S).card : ℝ)) ≤ (Sᶜ.card : ℝ) * (k / (p : ℝ)) := by
    calc
      _ = 𝔼 R ∈ B, ∑ x ∈ Sᶜ, if x ∈ R then (1 : ℝ) else 0 := by
        refine expect_congr rfl fun R _ => ?_
        rw [sum_boole]
        have h : Sᶜ.filter (fun x => x ∈ R) = R \ S := by
          ext x
          simp [and_comm]
        rw [h]
      _ = ∑ x ∈ Sᶜ, 𝔼 R ∈ B, if x ∈ R then (1 : ℝ) else 0 := expect_sum_comm _ _ _
      _ ≤ ∑ _x ∈ Sᶜ, (k / (p : ℝ)) := by
        refine Finset.sum_le_sum fun x _ => ?_
        simpa only [B, singleton_subset_iff, card_singleton, pow_one, ZMod.card] using
          Gram.inclusion_bound {x} k (by rwa [ZMod.card])
      _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]
  have hsum : (𝔼 R ∈ B, ((R ∩ S).card : ℝ)) + (𝔼 R ∈ B, ((R \ S).card : ℝ)) = k := by
    rw [← Finset.expect_add_distrib]
    refine Eq.trans ?_ (Finset.expect_const (nonempty_blocks hkp) (k : ℝ))
    refine expect_congr rfl fun R hR => ?_
    rw [← Nat.cast_add, card_inter_add_card_sdiff, (mem_powersetCard.mp hR).2]
  have hcp : S.card ≤ p := by simpa only [ZMod.card] using Finset.card_le_univ S
  rw [Finset.card_compl, ZMod.card, Nat.cast_sub hcp] at hub
  have hdiff : ((p : ℝ) - S.card) * (k / (p : ℝ)) = (k : ℝ) - (S.card : ℝ) * k / p := by
    field_simp
  rw [hdiff] at hub
  change _ ≤ 𝔼 R ∈ B, ((R ∩ S).card : ℝ)
  linarith

/-- Restricting to fewer than p columns removes the possible constant kernel. -/
theorem rank_columns (g : ZMod p → ℚ) (hg : ∃ x y, g x ≠ g y)
    (C : Finset (ZMod p)) (hC : C.card < p) :
    ((Matrix.circulant g).submatrix id (Subtype.val : C → ZMod p)).rank = C.card := by
  let T := Matrix.circulant g
  let U := T.submatrix id (Subtype.val : C → ZMod p)
  obtain ⟨z,_,hz⟩ := Finset.exists_mem_notMem_of_card_lt_card
    (t := Finset.univ) (s := C) (by rwa [Finset.card_univ, ZMod.card])
  have hi : Function.Injective U.mulVecLin := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro v hv
    let w : ZMod p → ℚ := fun i => if h : i ∈ C then v ⟨i,h⟩ else 0
    have hw : T.mulVec w = 0 := by
      funext i
      have hu := congrFun hv i
      rw [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct] at hu
      rw [Matrix.mulVec, dotProduct, ← Finset.sum_subset (Finset.subset_univ C)]
      · rw [Finset.sum_subtype C (p := fun j => j ∈ C) (fun _ => Iff.rfl)]
        simpa only [U, submatrix_apply, id_eq, w, dif_pos (Subtype.property _)] using hu
      · intro j _ hj
        simp [w, hj]
    funext j
    have h := circulant_ker_const g hg w hw j z
    simpa [w, hz] using h
  change Module.finrank ℚ (LinearMap.range U.mulVecLin) = C.card
  rw [LinearMap.finrank_range_of_inj hi, Module.finrank_pi, Fintype.card_coe]

omit [Fact p.Prime] in
private lemma row_inter_rank (T : Matrix (ZMod p) (ZMod p) ℚ) (C S R : Finset (ZMod p))
    (hs : LinearIndepOn ℚ (T.submatrix id (Subtype.val : C → ZMod p)).row (↑S)) :
    (R ∩ S).card ≤ rk T R C := by
  let U := T.submatrix (Subtype.val : R → ZMod p) (Subtype.val : C → ZMod p)
  let r : ↥(R ∩ S) → R := fun x => ⟨x.val, (Finset.mem_inter.mp x.prop).1⟩
  have hi : LinearIndependent ℚ (U.submatrix r id).row :=
    hs.mono (show (↑(R ∩ S : Finset (ZMod p)) : Set (ZMod p)) ⊆ ↑S from
      fun _ h => (Finset.mem_inter.mp h).2)
  have h := U.rank_submatrix_le r id
  rw [hi.rank_matrix, Fintype.card_coe] at h
  exact h

/-- The square sample meets a row basis in k²/p indices on average. -/
theorem avgRank_sq (g : ZMod p → ℚ) (hg : ∃ x y, g x ≠ g y)
    {k : ℕ} (_hk : 0 < k) (hkp : k < p) :
    (k : ℝ)^2/p ≤ avgRank (Matrix.circulant g) k := by
  unfold avgRank
  rw [Finset.expect_comm]
  apply le_trans (Finset.expect_const (nonempty_blocks hkp.le) _).symm.le
  refine Finset.expect_le_expect fun C hC => ?_
  have hc := (Finset.mem_powersetCard.mp hC).2
  obtain ⟨S,hS,hi⟩ := Gram.row_basis
    ((Matrix.circulant g).submatrix id (Subtype.val : C → ZMod p))
  rw [rank_columns g hg C (by omega), hc] at hS
  have hl := inter_lower hkp.le S
  rw [hS, ← pow_two] at hl
  refine hl.trans (Finset.expect_le_expect fun R _ => ?_)
  exact_mod_cast row_inter_rank (Matrix.circulant g) C S R hi

/-- Full sampling gives back the original rank. -/
theorem avgRank_full (g : ZMod p → ℚ) (hg : ∃ x y, g x ≠ g y) :
    (p : ℝ)-1 ≤ avgRank (Matrix.circulant g) p := by
  unfold avgRank
  have h := nonempty_blocks (p := p) le_rfl
  apply le_trans (Finset.expect_const h _).symm.le
  refine Finset.expect_le_expect fun R hR => ?_
  apply le_trans (Finset.expect_const h _).symm.le
  refine Finset.expect_le_expect fun C hC => ?_
  have eqU (X : Finset (ZMod p)) (hX : X ∈ Finset.univ.powersetCard p) : X = univ :=
    Finset.eq_univ_of_card _ ((Finset.mem_powersetCard.mp hX).2.trans (ZMod.card p).symm)
  rw [eqU R hR, eqU C hC]
  let U := (Finset.univ : Finset (ZMod p))
  let A := (Matrix.circulant g).submatrix (Subtype.val : ↥U → ZMod p)
    (Subtype.val : ↥U → ZMod p)
  let u : ZMod p → ↥U := fun i => ⟨i, Finset.mem_univ i⟩
  have hh := A.rank_submatrix_le u u
  change (Matrix.circulant g).rank ≤ rk (Matrix.circulant g) univ univ at hh
  have hp := (Fact.out : p.Prime).pos
  have hc := (circulant_rank_lower g hg).trans hh
  rw [sub_le_iff_le_add]
  exact_mod_cast (show p ≤ rk (Matrix.circulant g) univ univ + 1 by omega)

private lemma rank_pos_entry {α β : Type} [Fintype α] [Fintype β] (A : Matrix α β ℚ)
    (i : α) (j : β) (hij : A i j ≠ 0) : 0 < A.rank := by
  rw [Matrix.rank_eq_finrank_span_row]
  have hr : A.row i ∈ Submodule.span ℚ (Set.range A.row) :=
    Submodule.subset_span ⟨i,rfl⟩
  have hn : Nontrivial (Submodule.span ℚ (Set.range A.row)) := by
    refine ⟨⟨⟨A.row i,hr⟩, 0, fun h => hij ?_⟩⟩
    exact congrFun (congrArg Subtype.val h) j
  exact Module.finrank_pos

private lemma shifted_support_card (g : ZMod p → ℚ) (y : ZMod p) :
    (Finset.univ.filter fun x => g (x-y) ≠ 0).card =
      (Finset.univ.filter fun x => g x ≠ 0).card := by
  refine Finset.card_bij' (fun x _ => x-y) (fun z _ => z+y) ?_ ?_ ?_ ?_
  · intro x hx
    exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hx).2⟩
  · intro z hz
    simpa using hz
  · intro x _
    exact sub_add_cancel _ _
  · intro z _
    exact add_sub_cancel_right _ _

/-- A first sampled entry gives a rank contribution whenever it is nonzero. -/
theorem avgRank_support (g : ZMod p → ℚ) {m k : ℕ}
    (hm : ∀ c : ℚ, m ≤ (Finset.univ.filter fun x => g x ≠ c).card)
    (hk : 0 < k) (hkp : k ≤ p) :
    (m : ℝ)/p ≤ avgRank (Matrix.circulant g) k := by
  unfold avgRank
  rw [Finset.expect_comm]
  apply le_trans (Finset.expect_const (nonempty_blocks hkp) _).symm.le
  refine Finset.expect_le_expect fun C hC => ?_
  have hc := (Finset.mem_powersetCard.mp hC).2
  obtain ⟨y, hy⟩ := Finset.card_pos.mp (show 0 < C.card by omega)
  let S := Finset.univ.filter fun x => g (x-y) ≠ 0
  have hS : m ≤ S.card := (hm 0).trans_eq (shifted_support_card g y).symm
  have hk' : 0 < (k : ℝ) := by exact_mod_cast hk
  apply le_of_mul_le_mul_right _ hk'
  rw [div_mul_eq_mul_div, Finset.expect_mul]
  have h₁ : (m : ℝ)*k/p ≤ (S.card : ℝ)*k/p :=
    div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (by exact_mod_cast hS) hk'.le)
      (by positivity)
  refine h₁.trans ((inter_lower hkp S).trans (Finset.expect_le_expect fun R hR => ?_))
  by_cases h : (R ∩ S).Nonempty
  · obtain ⟨x,hx⟩ := h
    obtain ⟨hxr,hxs⟩ := Finset.mem_inter.mp hx
    have hp : 0 < rk (Matrix.circulant g) R C :=
      rank_pos_entry ((Matrix.circulant g).submatrix (Subtype.val : R → ZMod p)
        (Subtype.val : C → ZMod p)) ⟨x,hxr⟩ ⟨y,hy⟩ (Finset.mem_filter.mp hxs).2
    have hl : (R ∩ S).card ≤ k := (Finset.card_le_card Finset.inter_subset_left).trans_eq
      (Finset.mem_powersetCard.mp hR).2
    exact_mod_cast hl.trans (Nat.le_mul_of_pos_left _ hp)
  · rw [Finset.not_nonempty_iff_eq_empty.mp h, Finset.card_empty, Nat.cast_zero]
    positivity

end Littlewood

