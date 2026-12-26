module

public import Kondo.RadialIntegral
public import Kondo.RadialBeta
public import Kondo.RevDomain

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Radial

open Real DOS Reverse Bloch
open scoped ComplexConjugate

variable {N n m p q : ℕ} [NeZero N] {a b c d u v x y z : ℂ}


open MeasureTheory Set
variable {h s d : ℝ}

theorem cut_cost (hh : 0 ≤ h) (hd : d ≤ 1/80000000) (hn : n < 400000000000) :
    d*((n+1:ℝ)*rate h^n/level h^2) ≤ 0.004*(pref h*coeff h n) := by
  have hp := level_pos hh
  have hr := rate_pos h
  have hy : 3 ≤ √(level h) := le_sqrt_of_sq_le (by nlinarith [level_le hh])
  have hl : d ≤ 0.004*π/2 * √(level h) * wall (n+1) := by
    calc
      _ ≤ 0.004*3/2*3*(1/1300000:ℝ) := by linarith
      _ ≤ _ := by
        have hw := wall_pos (n+1)
        gcongr
        · exact pi_gt_three.le
        · exact beta_cap hn
  refine le_trans (mul_le_mul_of_nonneg_right hl (by positivity : 0 ≤
    (n+1:ℝ)*rate h^n/level h^2)) (le_of_eq ?_)
  rw [pref,coeff]
  field_simp
  rw [sq_sqrt hp.le]
  ring

theorem cut_weight (hh : 0 ≤ h) (hd : 0 < d) (hd' : d ≤ 1/80000000)
    (hn : n < 400000000000) :
    0.996*pref h * coeff h n ≤ ∫ s in Ioi d, weight h n s := by
  have he := slice hd.le (weight_int hh n) (fun s _ => weight_cap hh n s)
  rw [weight_integral hh,sub_zero] at he
  linarith only [he,cut_cost hh hd' hn]

end Radial

end Kondo
