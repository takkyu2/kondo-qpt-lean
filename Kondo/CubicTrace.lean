module

public import Kondo.CubicGreen
public import Kondo.CubicSeries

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

theorem cauchy (v w : Cube m → ℝ) :
    τ (fun k => v k * w k) ^ 2 ≤ τ (fun k => v k ^ 2) * τ (fun k => w k ^ 2) := by
  rw [τ,τ,τ,div_pow,div_mul_div_comm,← sq]
  exact div_le_div_of_nonneg_right (sum_mul_sq_le_sq_mul_sq univ v w) (sq_nonneg _)

theorem tail_end (m : ℕ) :
    tail m m ^ 2 ≤ wall (2*m) ^ 3 * (48*((4*m+6:ℕ):ℝ)) := by
  have h := cauchy (fun k : Cube m => walk k^m) (fun k => (Q k)⁻¹)
  have he (k : Cube m) : (walk k ^ m) ^ 2 = walk k ^ (2*m) := by rw [← pow_mul,mul_comm m]
  simp only [he,mean_walk (by omega : 2*m < 4*m+6)] at h
  exact h.trans (mul_le_mul_of_nonneg_left (green_mean m) (pow_nonneg (wall_pos _).le _))

theorem wall_small (hn : 10^64 ≤ n) : wall n ≤ 1/10^32 := by
  have hh : (10:ℝ)^64 ≤ n := by exact_mod_cast hn
  have hx := mul_le_mul_of_nonneg_right hh (sq_nonneg (wall n))
  nlinarith only [hx,wall_le n,sq_nonneg (wall n)]

theorem terminal (hm : 10^64 ≤ m) : tail m m ≤ 1/10^14 := by
  have he := wall_small (n := 2*m) (by omega)
  have hn := wall_upper (2*m)
  push_cast at hn
  have hz := tail_end m
  push_cast at hz
  have hx : 4*(m:ℝ)+6 ≤ 6*(3*(2*(m:ℝ))+1) := by linarith [Nat.cast_nonneg (α := ℝ) m]
  have hw := wall_pos (2*m)
  have h1 := mul_le_mul_of_nonneg_right hx (show 0 ≤ (wall (2*m))^3 by positivity)
  have h2 := mul_le_mul_of_nonneg_right hn hw.le
  nlinarith only [h1,h2,he,hz]

end Cubic

end Kondo
