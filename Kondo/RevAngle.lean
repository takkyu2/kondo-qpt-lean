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

open MeasureTheory Set

def atan (s : ℝ) := arctan (s/3)/3

theorem atan_deriv (s : ℝ) : HasDerivAt atan (w 0 s) s := by
  convert ((hasDerivAt_arctan (s/3)).comp s ((hasDerivAt_id' s).div_const 3)).div_const 3 using 1
  · rfl
  rw [w,pow_zero]
  field_simp
  ring

theorem atan_limit : Tendsto atan atTop (𝓝 (π/2/3)) :=
  ((tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds).comp
    (tendsto_id.atTop_div_const (by norm_num : (0:ℝ)<3))).div_const _

theorem w_int (n : ℕ) : IntegrableOn (w n) (Ioi 0) := by
  have hi : IntegrableOn (w 0) (Ioi 0) :=
    integrableOn_Ioi_deriv_of_nonneg' (fun x _ => atan_deriv x)
      (fun x _ => (w_pos 0 x).le) atan_limit
  have hc : Continuous (w n) := by unfold w base; fun_prop (disch := intros; positivity)
  refine hi.mono' hc.aestronglyMeasurable ?_
  filter_upwards with x
  rw [Real.norm_eq_abs,abs_of_pos (w_pos _ _)]
  conv_rhs => rw [w,pow_zero]
  exact w_bound n x

theorem w_zero : (∫ s in Ioi 0, w 0 s) = π/6 := by
  rw [integral_Ioi_of_hasDerivAt_of_tendsto' (fun x _ => atan_deriv x) (w_int 0) atan_limit]
  simp [atan]
  ring

end Reverse

end Kondo
