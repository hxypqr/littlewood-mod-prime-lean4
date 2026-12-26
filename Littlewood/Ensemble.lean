import Littlewood.Basic

/-! Finite averaging and partially defined predictors. -/
noncomputable section
namespace Littlewood
open Finset
open scoped BigOperators
open Classical

structure Mean (Ω : Type) where
  eval : (Ω → ℝ) → ℝ
  const : ∀ a, eval (fun _ => a) = a
  add : ∀ f g, eval (fun w => f w + g w) = eval f + eval g
  mul : ∀ (a : ℝ) f, eval (fun w => a * f w) = a * eval f
  mono : ∀ {f g}, (∀ w, f w ≤ g w) → eval f ≤ eval g

namespace Mean
variable {Ω : Type} (E : Mean Ω)

lemma sum {α : Type} (s : Finset α) (f : Ω → α → ℝ) :
    E.eval (fun w => ∑ i ∈ s, f w i) = ∑ i ∈ s, E.eval (fun w => f w i) := by
  induction s using Finset.induction_on with
  | empty => simp [E.const]
  | @insert i s hi ih => simp only [sum_insert hi, E.add, ih]

lemma sub (f g : Ω → ℝ) :
    E.eval (fun w => f w - g w) = E.eval f - E.eval g := by
  simp_rw [sub_eq_add_neg, ← neg_one_mul (g _), E.add, E.mul, neg_one_mul]

end Mean

structure Forecast (ι : Type) where
  val : Matrix ι ι ℚ
  rows : Finset ι
  cols : Finset ι

namespace Forecast
variable {ι : Type} [DecidableEq ι] [Fintype ι]

def miss (P : Forecast ι) (z : ι × ι) (a : ℚ) : ℝ :=
  if z.1 ∈ P.rows ∧ z.2 ∈ P.cols ∧ P.val z.1 z.2 ≠ a then 1 else 0

def errors (P : Forecast ι) (T : Matrix ι ι ℚ) : ℝ :=
  ∑ z : ι × ι, P.miss z (T z.1 z.2)

def bad (P : Forecast ι) : ℝ := (P.rowsᶜ.card : ℝ) + (P.colsᶜ.card : ℝ)

omit [Fintype ι] in
lemma miss_nn (P : Forecast ι) (z : ι × ι) (a : ℚ) : 0 ≤ P.miss z a := by
  unfold miss
  split <;> norm_num

end Forecast

variable {p : ℕ} [Fact p.Prime] {Ω : Type}

structure Estimates (E : Mean Ω) (P : Ω → Forecast (ZMod p))
    (f : ZMod p → ℚ) (k ρ : ℝ) : Prop where
  hrank : E.eval (fun w => ((P w).val.rank : ℝ)) ≤ k * ρ
  hbad : E.eval (fun w => (P w).bad) ≤ 2 * p * ρ
  herr : E.eval (fun w => (P w).errors (Matrix.circulant f)) ≤ (p:ℝ)^2 * ρ / k
  shift : ∀ (z : ZMod p × ZMod p) a,
    E.eval (fun w => (P w).miss z a) = E.eval (fun w => (P w).miss (z.1-z.2, 0) a)
  joint : ∀ (z : ZMod p × ZMod p) (a b : ℚ), a ≠ b →
    1 - 2 * ρ ≤ E.eval (fun w => (P w).miss z a) + E.eval (fun w => (P w).miss z b)

theorem Estimates.modal {E : Mean Ω} {P : Ω → Forecast (ZMod p)}
    {f : ZMod p → ℚ} {k ρ : ℝ} (h : Estimates E P f k ρ) :
    ∃ g : ZMod p → ℚ, ∀ (z : ZMod p × ZMod p) a, a ≠ g (z.1-z.2) →
      (1 - 2 * ρ) / 2 ≤ E.eval (fun w => (P w).miss z a) := by
  have hsel (x : ZMod p) : ∃ b : ℚ, ∀ a : ℚ, a ≠ b →
      (1 - 2 * ρ) / 2 ≤ E.eval (fun w => (P w).miss (x,0) a) := by
    by_cases he : ∃ b : ℚ, E.eval (fun w => (P w).miss (x,0) b) < (1 - 2 * ρ) / 2
    · obtain ⟨b, hb⟩ := he
      refine ⟨b, fun a hab => ?_⟩
      linarith [h.joint (x,0) a b hab]
    · push Not at he
      exact ⟨0, fun a _ => he a⟩
  choose g hg using hsel
  refine ⟨g, fun z a ha => ?_⟩
  rw [h.shift]
  exact hg _ a ha


