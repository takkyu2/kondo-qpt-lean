module

public import Kondo.RouteFlip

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

def X (n : ℕ) (a : Axis) (z : Z) := W 1 n z - W 1 n (z+E a)

theorem X_next (n : ℕ) (a : Axis) (z : Z) :
    X (n+1) a z = stepOp 1 (X n a) z := by
  rw [X,iter,iter,stepOp,stepOp,stepOp,add_sub_add_comm,← sum_sub_distrib,← mul_sub]
  congr 1
  refine sum_congr rfl fun b _ => ?_
  rw [X,X,show z+E a+E b = z+E b+E a by abel,show z+E a-E b = z-E b+E a by abel]
  ring

theorem wall_X (n : ℕ) {z : Z} {a : Axis} (hz : z a = 0) :
    X n a (z-E a) = -X n a z := by
  have ht : flip a (z-E a) = z+E a := by
    funext b
    by_cases hb : b=a <;> simp [flip,hb,hz]
  rw [X,X,sub_add_cancel,← ht,reflection,neg_sub]

theorem X_pos (n : ℕ) {z : Z} {a : Axis} (hz : 0 ≤ z a) : 0 ≤ X n a z := by
  induction n generalizing z with
  | zero =>
    have he : z+E a ≠ 0 := by
      intro h
      have := congrFun h a
      simp only [Pi.add_apply,E_eq,Pi.zero_apply] at this
      omega
    simp only [X,init,start,he,↓reduceIte,sub_zero]
    split <;> norm_num
  | succ n ih =>
    rw [X_next,stepOp,one_mul,← add_sum_erase univ _ (mem_univ a),← add_assoc]
    refine add_nonneg ?_ (sum_nonneg fun b hb => ?_)
    · have hp := ih (z := z+E a) (by simp; omega)
      rcases hz.eq_or_lt with h|h
      · rw [wall_X _ h.symm]
        linarith
      exact add_nonneg (ih hz) (add_nonneg hp (ih (by simp; omega)))
    have hv := E_ne (Ne.symm (mem_erase.mp hb).1)
    exact add_nonneg (ih (by simpa [hv])) (ih (by simpa [hv]))

end Routes

end Kondo
