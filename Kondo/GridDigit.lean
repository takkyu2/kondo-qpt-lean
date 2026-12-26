module

public import Kondo.GridAngle

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Grid

open Kondo.Cubic DOS Real
open scoped ComplexConjugate

variable {m n i j l N : ℕ} {x y z a b d : ℝ}

def digit (i : ℕ) := (1480560820014118504481873435856471517869934064726276201176556963694170638938268698228350341107478578146242542155353632000 >>> (25*(i%16))) % 2^25

def rounded (i : ℕ) : ℝ := (digit i:ℝ) / 10^7 - 1

theorem digit_mod (i : ℕ) : digit (i%16) = digit i := by simp [digit]

theorem digit_table (hi : i < 16) : digit i ≤ 20000000 := by
  interval_cases i <;> decide +kernel

theorem rounded_abs (i : ℕ) : |rounded i| ≤ 1 := by
  have hi : (digit i:ℝ) ≤ 20000000 := by
    rw [← digit_mod]
    exact_mod_cast digit_table (Nat.mod_lt i (by norm_num))
  rw [abs_le,rounded]
  constructor <;> linarith [Nat.cast_nonneg (α:=ℝ) (digit i)]

theorem fourth : c 4 = 0 := by
  have he : c 4 = -c 4 := flip (i:=4) (by norm_num)
  linarith

theorem second : 0.70710678 ≤ c 2 ∧ c 2 ≤ 0.70710679 := by
  have he : c 4 = 2*c 2^2 - 1 := cosine_square 2
  have hp := nonnegative (i:=2) (by decide)
  constructor <;> nlinarith only [he,hp,fourth]

theorem first : 0.9238795 ≤ c 1 ∧ c 1 ≤ 0.9238796 := by
  have he : c 2 = 2*c 1^2 - 1 := cosine_square 1
  have hp := nonnegative (i:=1) (by decide)
  constructor <;> nlinarith only [he,hp,second.1,second.2]

theorem third : 0.3826834 ≤ c 3 ∧ c 3 ≤ 0.3826835 := by
  have he : c 6 = 2*c 3^2 - 1 := cosine_square 3
  have ht : c 6 = -c 2 := flip (i:=2) (by decide)
  have hp := nonnegative (i:=3) (by decide)
  constructor <;> nlinarith only [he,hp,ht,second.1,second.2]

end Grid

end Kondo
