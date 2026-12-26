module

public import Kondo.RevWall
public import Kondo.RevMoment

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

def poly (N : ℕ) [NeZero N] (m : ℕ) (s : ℝ) := ∑ n ∈ range m, mom N n * w n s

theorem geom (hs : 0 < s) (k : ZMod N × ZMod N) (m : ℕ) :
    (∑ n ∈ range m, rev k^n * w n s) +
      rev k^m * base s^m / (s^2+‖honeyF k‖^2) = (s^2+‖honeyF k‖^2)⁻¹ := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [sum_range_succ,← ih,add_assoc]
    congr 1
    rw [w,pow_succ,pow_succ (base s),base,rev,band]
    field_simp
    ring

theorem poly_eq (m : ℕ) (s : ℝ) :
    poly N m s =
      avg (fun k : ZMod N × ZMod N => ∑ n ∈ range m, rev k^n*w n s) := by
  simp only [poly,mom,avg,div_mul_eq_mul_div,← sum_div,Finset.sum_mul]
  rw [sum_comm (s := range m)]

theorem partial_le (hs : 0 < s) (m : ℕ) :
    poly N m s ≤ avg (fun k : ZMod N × ZMod N => (s^2+‖honeyF k‖^2)⁻¹) := by
  rw [poly_eq]
  refine div_le_div_of_nonneg_right (sum_le_sum fun k _ => ?_) (by positivity)
  rw [← geom hs k m]
  have hh := (rev_bounds k).1
  have hb := base_pos s
  exact le_add_of_nonneg_right (by positivity)

end Reverse

end Kondo
