module

public import Kondo.RevSeriesUpper
public import Kondo.RevCoeff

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

open MeasureTheory Set Levels
variable {f h : ℝ → ℝ} {s d C B : ℝ}

def link (N : ℕ) [NeZero N] (m : ℕ) (s : ℝ) :=
  ∑ i ∈ range m, delta N i * w i s

theorem link_nn (N : ℕ) [NeZero N] (m : ℕ) (s : ℝ) : 0 ≤ link N m s :=
  sum_nonneg fun i _ => mul_nonneg (delta_nn _ _) (w_pos i s).le

theorem link_id (N : ℕ) [NeZero N] (m : ℕ) (s : ℝ) :
    s^2*poly N m s + 9*link N m s + mom N m * base s^m = 1 := by
  unfold poly link
  induction m with
  | zero => simp [mom_zero]
  | succ m ih =>
    rw [sum_range_succ,sum_range_succ,delta,pow_succ]
    have hh : (s^2+9)*w m s = base s^m := mul_div_cancel₀ _ (by positivity)
    have hu : 9*w m s = base s^m*base s := by rw [w,base]; ring
    linear_combination ih + mom N m * hh - mom N (m+1) * hu

theorem refined (hs : 0 < s) (m : ℕ) :
    s^2*DOS.avg (fun k : ZMod N × ZMod N => (s^2+‖honeyF k‖^2)⁻¹) ≤
      s^2*poly N m s + mom N m*base s^m := by
  rw [poly_eq,mom,DOS.avg,DOS.avg,DOS.avg,← mul_div_assoc,← mul_div_assoc,div_mul_eq_mul_div,← add_div,
    Finset.mul_sum,Finset.mul_sum,Finset.sum_mul,← sum_add_distrib]
  refine div_le_div_of_nonneg_right (sum_le_sum fun k _ => ?_) (by positivity)
  rw [← geom hs k m,mul_add]
  have hr := (rev_bounds k).1
  have hb := base_pos s
  apply add_le_add_right
  rw [← mul_div_assoc,div_le_iff₀ (by positivity)]
  have hx : 0 ≤ rev k^m*base s^m := by positivity
  linarith only [mul_nonneg hx (sq_nonneg ‖honeyF k‖)]

end Reverse

end Kondo
