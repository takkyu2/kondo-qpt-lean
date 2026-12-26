module

public import Kondo.CubicTrace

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

open Reverse

/-- Number of convolutions in the infrared filter. -/
def length : ℕ := 40000000000
def screen (k : Cube m) := walk k ^ length

theorem length_wall : wall length ≤ 0.00000289 := by
  have h := wall_upper length
  have he : (length:ℝ) = 40000000000 := by unfold length; norm_num
  rw [he] at h
  nlinarith only [h]

theorem screen_mean (hm : 10^64 ≤ m) : τ (@screen m) ≤ 1/10^15 := by
  have hn : length < 4*m+6 := by unfold length; omega
  unfold screen
  rw [mean_walk hn]
  exact (pow_le_pow_left₀ (wall_pos _).le length_wall 3).trans (by norm_num)

theorem screen_inv (hm : 10^64 ≤ m) : tail m length ≤ 0.000000483 := by
  have hn : length ≤ m := by unfold length; omega
  linarith only [tail_start (by unfold length; omega) hn,wall_pos m,length_wall,terminal hm]

end Cubic

end Kondo
