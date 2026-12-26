module

public import Kondo.CubicNorm
public import Kondo.ColdMode

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Cubic

open DOS Real
open scoped ComplexConjugate

variable {m n N : ℕ} {d s x y g T : ℝ} {K : Cube m → Cube m → ℝ}
  {w f v : Cube m → ℝ}

open Diffusion

def strength (m : ℕ) (d a : ℝ) := total (kernel m d)-a/8
def L (d a : ℝ) (k : Cube m) := (hat (kernel m d) k-a/8) / strength m d a

theorem L_zero {a : ℝ} (hc : 0 < strength m d a) : L d a (0 : Cube m) = 1 := by
  rw [L,hat_zero]
  exact div_self hc.ne'

theorem shifted_entry (m : ℕ) (a d : ℝ) (i j : Cube m) :
    shifted m d a i j = freeK (cubeJ m) d i j - (if i = j then a/8 else 0) := by
  by_cases hi : i = j <;> simp [shifted,hi]

end Cubic

end Kondo
