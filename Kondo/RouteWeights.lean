module

public import Kondo.RouteCross
public import Kondo.RouteCost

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

variable {a b : ℕ → ℕ} {i j k : ℤ}

def diff (a b : ℕ → ℕ) (n : ℕ) := a n - b n

theorem Rep.even (h : Rep 0 a i j k) (n : ℕ) :
    coefE (v3 i j k) n = a n / (6:ℝ)^n := by
  rw [coefE,← h n,Nat.cast_zero]

theorem Rep.odd (h : Rep 1 a i j k) (hb : Rep 1 b (i+1) j k) (hi : 0 ≤ i) (n : ℕ) :
    coefO 0 (v3 i j k) n = diff a b n / (7:ℝ)^n := by
  have he (l : ℕ) : X l 0 (v3 i j k) = (a l:ℝ)-b l := by
    rw [X,(move0 ..).1,← h l,← hb l,Nat.cast_one]
  have hp := X_pos n (show 0 ≤ v3 i j k 0 from hi)
  rw [he,sub_nonneg] at hp
  rw [coefO,he,diff,Nat.cast_sub (by exact_mod_cast hp)]

end Routes

end Kondo
