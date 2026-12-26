module

public import Kondo.BitNorm

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Pulse



theorem exp_gap {x : ℝ} (hx : 0 ≤ x) :
    2*(Real.exp x-1) ≤ x*(Real.exp x+1) := by
  let f := fun s => s*(Real.exp s+1) - 2*(Real.exp s-1)
  have hd (s : ℝ) : HasDerivAt f ((Real.exp s+1) + s*Real.exp s - 2*Real.exp s) s := by
    convert ((hasDerivAt_id' s).mul ((Real.hasDerivAt_exp s).add_const 1)).sub
      (((Real.hasDerivAt_exp s).sub_const 1).const_mul 2) using 1
    ring
  have hm : MonotoneOn f (Set.Ici (0:ℝ)) := by
    apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici _)
      (fun s _ => (hd s).continuousAt.continuousWithinAt) (fun s _ => (hd s).hasDerivWithinAt)
    intro s _
    have he := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (-s)) (Real.exp_pos s).le
    rw [← Real.exp_add,neg_add_cancel,Real.exp_zero] at he
    linarith
  have hh := hm (show (0:ℝ) ∈ Set.Ici 0 from le_rfl) hx hx
  simpa [f] using hh

def tilt (x t : ℝ) := 2*t / (Real.exp x+1)

theorem residual_le {x : ℝ} (hx : 0 ≤ x) (u t : ℝ) :
    2*u*t - x*t^2 ≤ u^2/2 + 2*u*tilt x t - (Real.exp x-1)*(tilt x t)^2 := by
  have ht := exp_gap hx
  have hp : 0 < Real.exp x + 1 := by positivity
  have he : 2*(t-tilt x t)^2 + (Real.exp x-1)*(tilt x t)^2 =
      (2*(Real.exp x-1)/(Real.exp x+1))*t^2 := by
    unfold tilt
    field_simp
    ring
  have hl := mul_le_mul_of_nonneg_right ((div_le_iff₀ hp).mpr ht) (sq_nonneg t)
  linarith only [he,hl,sq_nonneg (u - 2*(t-tilt x t))]

end Pulse

end Kondo
