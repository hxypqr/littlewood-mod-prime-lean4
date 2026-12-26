import Littlewood

/-! Verify the normalization and quantifiers without any project definitions. -/
open Finset
open scoped BigOperators

example {p : ℕ} [Fact p.Prime] (f : ZMod p → ℤ) :
    Real.log (1 + ((sInf (Set.range fun c : ℝ =>
      (Finset.univ.filter fun x => (f x : ℝ) ≠ c).card) : ℕ) : ℝ)) / 70 ≤
      ∑ r ∈ Finset.univ.erase (0 : ZMod p), ‖(p : ℂ)⁻¹ *
        ∑ x : ZMod p, Complex.exp (-2 * Real.pi * Complex.I * (x.val : ℂ) * r.val / p) *
          (f x : ℂ)‖ :=
  Littlewood.theorem_A1_exp f

example {p : ℕ} [Fact p.Prime] (f : ZMod p → ℚ) (m k : ℕ)
    (hm : ∀ c : ℚ, m ≤ (Finset.univ.filter fun x => f x ≠ c).card)
    (hk : 0 < k) (hkp : k ≤ p) :
    (k : ℝ) / 8 * min 1 ((k:ℝ)*m/p) ≤
    𝔼 R ∈ (Finset.univ : Finset (ZMod p)).powersetCard k,
    𝔼 C ∈ (Finset.univ : Finset (ZMod p)).powersetCard k,
      ((Matrix.of (fun i : R => fun j : C => f (i.val - j.val))).rank : ℝ) :=
  Littlewood.lemma_A2 f m k hm hk hkp

#check Littlewood.theorem_A1_exp
#check Littlewood.theorem_A1_sharp
#check Littlewood.indicator_A1_exp
#print axioms Littlewood.lemma_A2
#print axioms Littlewood.theorem_A1
#print axioms Littlewood.theorem_A1_exp
#print axioms Littlewood.theorem_A1_sharp
#print axioms Littlewood.indicator_A1_exp

open Lean Elab Command


set_option maxHeartbeats 0 in
run_cmd do
  let env ← getEnv
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let mut count : Nat := 0
  let mut modules : Nat := 0
  let mut statements : Nat := 0
  for m in env.header.moduleNames, data in env.header.moduleData do
    unless (`Littlewood).isPrefixOf m do continue
    modules := modules + 1
    for name in data.constNames do
      count := count + 1
      let some decl := env.find? name | throwError "Missing {name} from {m}"
      if decl.isAxiom then throwError "Axiom in the project {name}"
      if decl.isTheorem then statements := statements + 1
      for ax in (← Lean.collectAxioms name) do
        unless allowed.contains ax do throwError "Unexpected axiom {ax} in {name}"
  if modules == 0 || count == 0 then throwError "No Littlewood declarations found"
  logInfo m!"Checked {modules} modules and {count} declarations, including {statements} theorem declarations (generated declarations included)."
  logInfo m!"All axiom dependencies belong to {allowed}."


