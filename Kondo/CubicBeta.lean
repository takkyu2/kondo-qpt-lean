module

public import Kondo.RevCentral
public import Kondo.RevWeight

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

theorem wall_upper (n : ℕ) : (3*(n:ℝ)+1) * wall n ^ 2 ≤ 1 := by
  induction n with
  | zero => norm_num [wall_zero]
  | succ n ih =>
    rw [Nat.cast_add,Nat.cast_one,wall_succ]
    apply le_trans _ ih
    field_simp
    nlinarith only [show 0 ≤ (n:ℝ)*(wall n)^2 by positivity]

theorem wall_tail (n : ℕ) (hn : 1000 ≤ n) :
    wall n ^ 3 ≤ 0.668 * (wall n - wall (n+1)) := by
  rw [wall_half]
  have hw : 0 ≤ wall n := by rw [wall_formula]; positivity
  have h0 : (1000:ℝ) ≤ n := by exact_mod_cast hn
  rw [← mul_div_assoc,le_div_iff₀ (by positivity)]
  have he := mul_le_mul_of_nonneg_right (wall_upper n) hw
  linarith only [he,mul_nonneg (sub_nonneg.mpr h0) (show 0 ≤ wall n ^ 3 by positivity),
    show 0 ≤ wall n^3 by positivity]

end Cubic

end Kondo
