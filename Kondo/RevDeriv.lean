module

public import Kondo.RevWall

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Reverse

open Real Trinomial

variable {n k m i j : ℕ} {x y z : ℝ}

theorem dw (n : ℕ) (s : ℝ) : HasDerivAt (fun x => x*w n x)
    (((2:ℝ)*n+2)*w (n+1) s-(2*n+1)*w n s) s := by
  have hh := (((hasDerivAt_id' s).pow 2).add_const 9).pow (n+1)
  have he := (hasDerivAt_id' s).mul ((hasDerivAt_const s ((9:ℝ)^n)).div hh
    (by change (s^2+9)^(n+1) ≠ 0; positivity))
  simp only [w_eq]
  convert he using 1
  simp only [Pi.div_apply,Pi.pow_apply,Nat.cast_ofNat,Nat.cast_add,Nat.cast_one,Nat.add_sub_cancel,
    Pi.mul_apply,pow_succ _ n,pow_succ _ (n+1)]
  field_simp
  ring

theorem dw_lim (n : ℕ) : Tendsto (fun x => x*w n x) atTop (𝓝 0) := by
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (tendsto_inv_atTop_zero (𝕜 := ℝ))
  · filter_upwards [eventually_gt_atTop (0:ℝ)] with x hx
    exact mul_nonneg hx.le (w_pos _ _).le
  filter_upwards [eventually_gt_atTop (0:ℝ)] with x hx
  refine (mul_le_mul_of_nonneg_left (w_bound _ _) hx.le).trans ?_
  rw [← mul_div_assoc,← one_div,div_le_div_iff₀ (by positivity) hx]
  nlinarith

end Reverse

end Kondo
