module

public import Kondo.RevSeries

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

variable {s : ℝ}

theorem partial_ge (hs : 0 < s) (m : ℕ) :
    avg (fun k : ZMod N × ZMod N => (s^2+‖honeyF k‖^2)⁻¹) ≤
      poly N m s + mom N m / s^2 := by
  rw [poly_eq,mom,avg,avg,avg,div_right_comm _ _ (s^2),← add_div,
    Finset.sum_div (s := univ) (a := s^2),← sum_add_distrib]
  refine div_le_div_of_nonneg_right (sum_le_sum fun k _ => ?_) (by positivity)
  rw [← geom hs k m]
  have hr := (rev_bounds k).1
  apply add_le_add_right
  refine (div_le_div_of_nonneg_right (mul_le_of_le_one_right (pow_nonneg hr m)
    (pow_le_one₀ (base_pos s).le (base_max s) (n := m))) (by positivity)).trans ?_
  exact div_le_div_of_nonneg_left (by positivity) (by positivity) (by nlinarith)

theorem partial_nn (N : ℕ) [NeZero N] (m : ℕ) (s : ℝ) : 0 ≤ poly N m s :=
  sum_nonneg fun n _ => mul_nonneg (mom_nn N n) (w_pos n s).le

end Reverse

end Kondo
