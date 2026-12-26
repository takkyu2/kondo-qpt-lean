module

public import Kondo.RouteAxis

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

theorem three_zero : v3 0 0 0 = 0 := by ext a; fin_cases a <;> rfl

theorem three_unit : v3 1 0 0 = E 0 := by ext a; fin_cases a <;> simp [v3,E]

theorem two_axes (q : ℝ) (n : ℕ) :
    4 * W q n (v3 1 1 0) = W q (n+1) (v3 1 0 0) -
      (q * W q n (v3 1 0 0) + W q n (v3 2 0 0) + W q n (v3 0 0 0)) := by
  rw [cluster]
  norm_num only [show (1:ℤ)+1 = 2 by norm_num,sub_self,zero_add,zero_sub]
  rw [(flip_count q n 1 1 0).2.1,(flip_count q n 1 0 1).2.2,swap_last q n 1 1 0]
  ring

theorem three_axes (q : ℝ) (n : ℕ) :
    2 * W q n (v3 1 1 1) = W q (n+1) (v3 1 1 0) -
      (q * W q n (v3 1 1 0) + 2*(W q n (v3 2 1 0) + W q n (v3 1 0 0))) := by
  rw [cluster]
  norm_num only [show (1:ℤ)+1 = 2 by norm_num,sub_self,zero_add,zero_sub]
  rw [(flip_count q n 1 1 1).2.2,swap_first q n 2 1 0,swap_first q n 1 0 0]
  ring

end Routes

end Kondo
