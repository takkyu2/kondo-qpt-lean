module

public import Kondo.CWalkCount

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace CWalk

open DOS Real Reverse
open scoped ComplexConjugate

variable {m n l i j r N : ℕ} {s d g : ℝ}

def cat (n : ℕ) := cb n/(n+1)

theorem cat_cast (n : ℕ) : (cat n : ℝ) = cb n / (n+1:ℝ) := by
  have hh : n+1 ∣ cb n := by rw [central]; exact Nat.succ_dvd_centralBinom _
  rw [cat,Nat.cast_div hh (by positivity),Nat.cast_add,Nat.cast_one]

def dcode (n : ℕ) := pairSum closed n * cat (2*n)

set_option maxRecDepth 6000 in
set_option maxHeartbeats 3000000 in
theorem dcert :
    1058427 * 576^48 ≤ Reverse.weighted dcode 576 48 * 1000000 ∧
    Reverse.weighted dcode 576 48 * 1000000 ≤ 1058428 * 576^48 := by decide +kernel

end CWalk

end Kondo
