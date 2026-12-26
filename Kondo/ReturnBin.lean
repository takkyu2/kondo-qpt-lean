module

public import Kondo.HoneyMode

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Trinomial

open Real

variable {n k : ℕ} {x y z : ℝ}

def bin (n k : ℕ) : ℝ := n.choose k

def paths (n k : ℕ) : ℝ := (bin n k)^2*bin (2*k) k
def loops (n : ℕ) : ℝ := ∑ k ∈ range (n+1), paths n k
def back (n : ℕ) : ℝ := loops n/(9:ℝ)^n

theorem zero (h : n < k) : bin n k = 0 := by simp [bin,Nat.choose_eq_zero_of_lt h]

theorem right (n k : ℕ) : (k+1:ℝ)*bin n (k+1) = ((n:ℝ)-k)*bin n k := by
  by_cases h : k ≤ n
  · have hh := congrArg (fun m : ℕ => (m:ℝ)) (Nat.choose_succ_right_eq n k)
    push_cast [Nat.cast_sub h] at hh
    rw [bin,bin,mul_comm,hh,mul_comm]
  rw [zero (by omega : n < k+1),zero (by omega : n < k),mul_zero,mul_zero]

theorem up (n k : ℕ) : (n+1:ℝ)*bin n k = (n+1-(k:ℝ))*bin (n+1) k := by
  by_cases h : k ≤ n+1
  · have hh := congrArg (fun m : ℕ => (m:ℝ)) (Nat.choose_mul_succ_eq n k)
    rw [Nat.cast_mul,Nat.cast_mul,Nat.cast_sub h,Nat.cast_add,Nat.cast_one] at hh
    rw [bin,bin,mul_comm,hh,mul_comm]
  rw [zero (by omega : n < k),zero (by omega : n+1 < k),mul_zero,mul_zero]

theorem center (k : ℕ) :
    (k+1:ℝ)*bin (2*(k+1)) (k+1) = 2*(2*k+1:ℝ)*bin (2*k) k := by
  rw [show 2*(k+1) = 2*k+1+1 by omega]
  have ha := up (2*k) k
  have hb := right (2*k+1) k
  have hc := up (2*k+1) (k+1)
  push_cast at ha hb hc
  linear_combination -2 * ha + 2 * hb - hc

end Trinomial

end Kondo
