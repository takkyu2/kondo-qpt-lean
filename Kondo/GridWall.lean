module

public import Kondo.GridNear
public import Kondo.CWalkSize

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Grid

open Kondo.Cubic DOS Real
open scoped ComplexConjugate

variable {m n i j l N : ℕ} {x y z a b d : ℝ}

open Reverse CWalk

theorem even (hn : 2*n ≤ m) : τ (fun k : Cube m => γ k ^ (2*n)) = μ n := by
  rw [gamma_sum hn,Routes.origin_even,μ_code,pow_mul]
  norm_num

theorem odd (hn : 2*n+1 ≤ m) : τ (fun k : Cube m => γ k ^ (2*n+1)) = 0 := by
  rw [gamma_sum hn,Routes.origin_odd,zero_div]

theorem decay (hn : 90 ≤ n) :
    μ n ≤ 0.843*(wall n-wall (n+1)) := by
  have h : (90:ℝ) ≤ n := by exact_mod_cast hn
  have hp := wall_pos n
  rw [μ,wall_half]
  apply (mul_le_mul_of_nonneg_right (Trinomial.back_upper (show 1 ≤ n by omega)) hp.le).trans
  field_simp
  nlinarith only [hp,mul_le_mul_of_nonneg_right h hp.le]

theorem wall_90 : wall 90 ≤ 0.061 := by
  have he := wall_upper 90
  norm_num at he
  nlinarith only [he]

theorem moment_cap (hn : 1 ≤ n) : (n:ℝ) * μ n ≤ wall n := by
  have hh := (le_div_iff₀ (by positivity : (0:ℝ)<n)).mp (Trinomial.back_upper hn)
  rw [μ,← mul_assoc,mul_comm (n:ℝ)]
  exact mul_le_of_le_one_left (wall_pos _).le (by linarith)

end Grid

end Kondo
