module

public import Kondo.RadialWallis
public import Kondo.BlochChar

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


theorem beta_lower (n : ℕ) :
    1 ≤ 4*(n+1:ℝ)*wall (n+1)^2 := by
  induction n with
  | zero => norm_num [wall_succ,wall_zero]
  | succ n ih =>
    have hi : 4*(n+1:ℝ)*wall (n+1)^2 ≤ 4*((n:ℝ)+1+1)*wall (n+1+1)^2 := by
      rw [wall_succ (n+1),Nat.cast_add,Nat.cast_one]
      field_simp
      nlinarith only [sq_nonneg (wall (n+1))]
    push_cast
    exact ih.trans hi

theorem beta_cap (hn : n < 400000000000) : 1/1300000 ≤ wall (n+1) := by
  have he : (n:ℝ)+1 ≤ 400000000000 := by exact_mod_cast (show n+1 ≤ 400000000000 by omega)
  have ht := (beta_lower n).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left he (show (0:ℝ) ≤ 4 by norm_num)) (sq_nonneg _))
  nlinarith [wall_pos (n+1)]

theorem beta_square {t : ℝ} (ht : 0 ≤ t) (m : ℕ) :
    (∑ n ∈ range m, t^n) ≤ (∑ n ∈ range m, wall n*t^n)^2 := by
  have hc (n : ℕ) : conv (fun k => wall k*t^k) n = t^n := by
    calc
      _ = conv wall n*t^n := by
        rw [conv,conv,Finset.sum_mul]
        refine sum_congr rfl fun i hi => ?_
        rw [mul_mul_mul_comm,← pow_add,Nat.add_sub_of_le (Nat.le_of_lt_succ (mem_range.mp hi))]
      _ = _ := by rw [beta_conv,one_mul]
  refine le_trans ?_ (Reverse.bounds (fun k => wall k*t^k) (fun k =>
    mul_nonneg (wall_pos k).le (pow_nonneg ht k)) m).1
  simp only [hc,le_refl]

end Radial

end Kondo
