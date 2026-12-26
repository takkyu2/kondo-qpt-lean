module

public import Kondo.CubicArc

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

@[simp] theorem Q_zero (m : ℕ) : Q (0 : Cube m) = 0 := by simp [qaxis]

theorem green_cap (k : Cube m) :
    (Q k)⁻¹ ^ 2 ≤ ((4*m+6:ℕ):ℝ)^4 * (1/((radius k:ℝ)+1)^4) := by
  by_cases hk : k = 0
  · rw [hk,Q_zero,_root_.inv_zero]
    norm_num
    positivity
  have hr : (1:ℝ) ≤ radius k := by exact_mod_cast radius_pos hk
  have h : ((radius k:ℝ)+1)^2 ≤ ((4*m+6:ℕ):ℝ)^2 * Q k :=
    (pow_le_pow_left₀ (by positivity) (show (radius k:ℝ)+1 ≤ 4*radius k by linarith) 2).trans
      (gap_arc k)
  have hq := Q_pos hk
  rw [inv_pow,← mul_div_assoc,mul_one,inv_eq_one_div,div_le_div_iff₀ (by positivity) (by positivity)]
  simpa only [one_mul,mul_pow,← pow_mul] using pow_le_pow_left₀ (by positivity) h 2

theorem volume_eq (m : ℕ) :
    (Fintype.card (Cube m) : ℝ) = ((4*m+6:ℕ):ℝ)^3 := by simp [Period]

theorem green_mean (m : ℕ) :
    τ (fun k : Cube m => (Q k)⁻¹ ^ 2) ≤ 48*((4*m+6:ℕ):ℝ) := by
  rw [τ,div_le_iff₀ (volume m),volume_eq]
  apply (sum_le_sum fun k _ => green_cap k).trans
  rw [← Finset.mul_sum]
  have he := radial_bound m (fun i => 1/((i:ℝ)+1)^4) (fun _ => by positivity)
  have hf := (radial4 (4*m+6)).trans (sub_le_self _ (by positivity))
  have hh := he.trans (mul_le_mul_of_nonneg_left hf (by norm_num))
  exact (mul_le_mul_of_nonneg_left hh (show 0 ≤ ((4*m+6:ℕ):ℝ)^4 by positivity)).trans_eq (by ring)

end Cubic

end Kondo
