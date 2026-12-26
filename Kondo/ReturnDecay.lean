module

public import Kondo.ReturnRatio
public import Kondo.ReturnSum

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Trinomial

open Real

variable {n k : ℕ} {x y z : ℝ}

theorem first : back 1 = 1/3 ∧ back 2 = 5/27 := by
  norm_num [back,loops,sum_range_succ,paths,bin,Nat.choose]

theorem adjacent (hn : 1 ≤ n) :
    n*back n ≤ (n+1:ℝ)*back (n+1) ∧
    (4*n+5:ℝ)*back (n+1) ≤ (4*n+1:ℝ)*back n := by
  induction n, hn using Nat.le_induction with
  | base => norm_num [first.1,first.2]
  | succ n hn ih =>
    have ht : (1:ℝ) ≤ n := by exact_mod_cast hn
    have h1 := grow ht (back_nn (n+1)) (back_rec n) ih.1
    have h2 := shrink ht (back_nn (n+1)) (back_rec n) ih.2
    rw [Nat.cast_add,Nat.cast_one,show (n:ℝ)+1+1=n+2 by ring]
    exact ⟨h1,h2⟩

theorem envelope (hn : 1 ≤ n) : (4*n+1:ℝ)*back n ≤ 5/3 := by
  induction n, hn using Nat.le_induction with
  | base => norm_num [first.1]
  | succ n hn ih =>
    push_cast
    linarith only [ih,(adjacent hn).2]

theorem back_upper (hn : 1 ≤ n) : back n ≤ (5/12:ℝ)/n := by
  rw [le_div_iff₀ (by positivity)]
  linarith only [envelope hn,back_nn n]

theorem difference (hn : 1 ≤ n) :
    back n - back (n+1) ≤ (5/12:ℝ)/(n:ℝ)^2 := by
  rw [le_div_iff₀ (by positivity)]
  have h := mul_le_mul_of_nonneg_left (adjacent hn).1
    (show 0 ≤ (n:ℝ) by positivity)
  have ht := (le_div_iff₀ (by positivity : 0 < ((n+1:ℕ):ℝ))).mp (back_upper
    (show 1 ≤ n+1 by omega))
  push_cast at ht
  linarith only [h,ht,back_nn (n+1)]

end Trinomial

end Kondo
