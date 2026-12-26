module

public import Kondo.RevJet

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Reverse

open Real Trinomial

variable {n k m i j : ℕ} {x y z : ℝ}

theorem two_zero (x : ℝ) : two 0 x = 0 := by simp [two]

theorem two_mul (n : ℕ) (x : ℝ) : x*two (n+1) x = (n+1:ℝ)*n*x^n := by
  cases n <;> simp [two,pow_succ]
  ring

theorem front (n : ℕ) (x : ℝ) :
    node (n+1) 0 x =
      9*(n+2:ℝ)^2*x^(n+2) - (10*(n+2:ℝ)*(n+1)+3)*x^(n+1) + (n+1:ℝ)^2*x^n := by
  have he := two_mul n x
  simp only [node,jet,one,two_zero,dp,p,Nat.cast_add,Nat.cast_one,Nat.cast_zero,
    pow_zero,Nat.add_sub_cancel,pow_succ]
  linear_combination ((1-x)*(1-9*x)) * he

theorem rear (n : ℕ) (x : ℝ) :
    node 0 (n+1) x =
      -9*(n+2:ℝ)^2*(1-x)^(n+2) + (17*(n+2:ℝ)*(n+1)+6)*(1-x)^(n+1) -
        8*(n+1:ℝ)^2*(1-x)^n := by
  have he := two_mul n (1-x)
  simp only [node,jet,one,two_zero,dp,p,Nat.cast_add,Nat.cast_one,Nat.cast_zero,
    pow_zero,Nat.add_sub_cancel,pow_succ]
  linear_combination (x*(1-9*x)) * he

end Reverse

end Kondo
