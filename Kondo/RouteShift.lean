module

public import Kondo.RouteBase

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Routes

open DOS Real
open scoped ComplexConjugate

variable {m n l i j r : ℕ} {s d g q : ℝ}

def slope (a : Axis) (f : Z → ℝ) (z : Z) := f (z-E a) - f (z+E a)

theorem commute (a : Axis) (f : Z → ℝ) (z : Z) :
    slope a (stepOp q f) z = stepOp q (slope a f) z := by
  rw [slope,stepOp,stepOp,stepOp,slope,mul_sub,add_sub_add_comm]
  congr 1
  rw [← sum_sub_distrib]
  refine sum_congr rfl fun b _ => ?_
  rw [slope,slope,show z-E a+E b = z+E b-E a by abel,show z-E a-E b = z-E b-E a by abel,
    show z+E a+E b = z+E b+E a by abel,show z+E a-E b = z-E b+E a by abel]
  ring

theorem times (a : Axis) (f : Z → ℝ) (z : Z) :
    z a * stepOp q f z = stepOp q (fun y => y a * f y) z + slope a f z := by
  rw [stepOp,stepOp,mul_add,Finset.mul_sum,add_assoc,mul_left_comm (z a : ℝ)]
  congr 1
  rw [add_comm _ (slope a f z),← sub_eq_iff_eq_add,← sum_sub_distrib,sum_eq_single a]
  · simp only [Pi.add_apply,Pi.sub_apply,E_eq,Int.cast_add,Int.cast_one,Int.cast_sub,slope]
    ring
  · intro b _ hb
    rw [Pi.add_apply,Pi.sub_apply,E_ne (Ne.symm hb),sub_zero,add_zero,mul_add,sub_self]
  simp

theorem ibp (q : ℝ) (n : ℕ) (z : Z) (a : Axis) :
    z a * W q (n+1) z = (n+1:ℝ) * slope a (W q n) z := by
  have he (y : Z) : (y a:ℝ)*W q 0 y = 0 := by
    rw [init,start]
    split
    · subst y; simp
    simp
  induction n generalizing z with
  | zero =>
    rw [iter,times]
    simp only [stepOp,he,mul_zero,add_zero,sum_const_zero,zero_add,Nat.cast_zero,one_mul]
  | succ n ih =>
    have ht : slope a (W q (n+1)) z = stepOp q (slope a (W q n)) z := commute _ _ _
    rw [iter,times,ht]
    simp only [stepOp,ih,Nat.cast_succ,← mul_add,← Finset.mul_sum]
    ring

end Routes

end Kondo
