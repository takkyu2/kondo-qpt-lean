module

public import Kondo.GridRest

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

open CWalk

theorem gap_sq (m : ℕ) :
    τ (fun k : Cube m => (1-γ k)⁻¹ ^ 2) ≤ 1728*((4*m+6:ℕ):ℝ) := by
  have he (k : Cube m) : (1-γ k)⁻¹ ^ 2 = 36*((Cubic.Q k)⁻¹ ^ 2) := by
    rw [γ,sub_sub_cancel,inv_div,div_pow]
    ring
  simp only [τ,he,← Finset.mul_sum,mul_div_assoc]
  have hh := green_mean m
  unfold τ at hh
  linarith only [hh]

theorem end_small (hm : 10^64 ≤ m) (hn : n = m/4) : rest m n ≤ 1/10^12 := by
  have he := cauchy (fun k : Cube m => γ k^(2*n)) (fun k => (1-γ k)⁻¹)
  have hp (k : Cube m) : (γ k^(2*n))^2 = γ k^(2*(2*n)) := by
    rw [← pow_mul,mul_comm (2*n)]
  simp only [hp,even (show 2*(2*n) ≤ m by omega)] at he
  have hb := he.trans (mul_le_mul_of_nonneg_left (gap_sq m) (μ_pos _))
  have h0 : 10^60 ≤ (↑(2*n:ℕ):ℝ) := by exact_mod_cast (by omega : 10^60 ≤ 2*n)
  have hv := mul_le_mul_of_nonneg_right h0 (sq_nonneg (Reverse.wall (2*n)))
  have hw : Reverse.wall (2*n) ≤ 1/10^30 := by
    nlinarith only [hv,Reverse.wall_le (2*n)]
  have ht : ((4*m+6:ℕ):ℝ) ≤ 10*↑(2*n:ℕ) := by exact_mod_cast (by omega : 4*m+6 ≤ 10*(2*n))
  have hh := (moment_cap (show 1 ≤ 2*n by omega)).trans hw
  unfold rest
  nlinarith only [hb,hh,mul_le_mul_of_nonneg_right ht (μ_pos (2*n))]

theorem rest_90 (hm : 10^64 ≤ m) : rest m 90 ≤ 0.05143 := by
  have ht := walk_down (le_refl 90) (by omega : 90 ≤ m/4) (by omega : 2*(m/4) ≤ m)
  linarith only [ht,wall_90,end_small hm rfl,Reverse.wall_pos (m/4)]

end Grid

end Kondo
