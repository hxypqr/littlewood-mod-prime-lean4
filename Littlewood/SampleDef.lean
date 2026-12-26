import Littlewood.Basic

/-! # Uniform block sizes and the mean rank at the endpoint -/

noncomputable section
namespace Littlewood
open Finset
open scoped BigOperators

/-- Average first over the two sizes below k, and then uniformly over subsets. -/
def sample (ι : Type) [Fintype ι] (k : ℕ) (f : Finset ι → Finset ι → ℝ) : ℝ :=
  𝔼 s ∈ range k, 𝔼 t ∈ range k, 𝔼 R ∈ univ.powersetCard s,
    𝔼 C ∈ univ.powersetCard t, f R C

/-- The mean rank of the uniform square sample. -/
def avgRank {ι : Type} [Fintype ι] [DecidableEq ι]
    (T : Matrix ι ι ℚ) (k : ℕ) : ℝ :=
  𝔼 R ∈ univ.powersetCard k, 𝔼 C ∈ univ.powersetCard k, (rk T R C : ℝ)

end Littlewood
