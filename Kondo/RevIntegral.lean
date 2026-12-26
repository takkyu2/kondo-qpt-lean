module

public import Kondo.RevAngle
public import Kondo.RevDeriv

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Reverse

open Real Trinomial

variable {n k m i j : ℕ} {x y z : ℝ}

open DOS
variable {N : ℕ} [NeZero N]

open MeasureTheory Set

theorem w_integral (n : ℕ) : (∫ s in Ioi 0, w n s) = (π/6)*wall n := by
  induction n with
  | zero => rw [wall_zero,w_zero,mul_one]
  | succ n ih =>
    have hv := integral_Ioi_of_hasDerivAt_of_tendsto' (fun x _ => dw n x)
      (a := 0) (((w_int (n+1)).const_mul _).sub ((w_int n).const_mul _)) (dw_lim n)
    rw [integral_sub ((w_int (n+1)).const_mul _) ((w_int n).const_mul _),
      integral_const_mul,integral_const_mul,ih,zero_mul,sub_zero] at hv
    rw [wall_succ]
    field_simp
    linarith only [hv]

end Reverse

end Kondo
