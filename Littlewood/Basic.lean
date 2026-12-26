import Mathlib

noncomputable section
namespace Littlewood
variable {ι : Type} [Fintype ι] [DecidableEq ι]
def rk (T : Matrix ι ι ℚ) (R C : Finset ι) : ℕ :=
  (T.submatrix (fun i : R => (i : ι)) (fun j : C => (j : ι))).rank

def goodRow (T : Matrix ι ι ℚ) (R C : Finset ι) (x : ι) : Prop :=
  rk T (insert x R) C = rk T R C
def goodCol (T : Matrix ι ι ℚ) (R C : Finset ι) (y : ι) : Prop :=
  rk T R (insert y C) = rk T R C
end Littlewood

