module

public import Kondo.GridWall
public import Kondo.CubicTrace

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

open Reverse CWalk

def rest (m n : ℕ) := τ (fun k : Cube m => γ k^(2*n) * (1-γ k)⁻¹)

theorem go_next (hn : 90 ≤ n) (hl : 2*n+1 ≤ m) :
    rest m n ≤ 0.843*(wall n-wall (n+1)) + rest m (n+1) := by
  have hh (k : Cube m) : γ k^(2*n) * (1-γ k)⁻¹ ≤ γ k^(2*n) + γ k^(2*n+1) +
      γ k^(2*(n+1)) * (1-γ k)⁻¹ := by
    by_cases he : γ k = 1
    · simp [he]
    apply le_of_eq
    rw [pow_succ,show 2*(n+1) = 2*n+2 by omega,pow_add]
    field_simp [sub_ne_zero.mpr (Ne.symm he)]
    ring
  have ht := div_le_div_of_nonneg_right (sum_le_sum (s := univ) fun k _ => hh k) (volume m).le
  have he := even (by omega : 2*n ≤ m)
  have ho := odd hl
  unfold τ at he ho
  rw [sum_add_distrib,sum_add_distrib,add_div,add_div,he,ho,add_zero] at ht
  exact ht.trans (add_le_add_left (decay hn) _)

theorem walk_down (hn : 90 ≤ n) (hh : n ≤ l) (hl : 2*l ≤ m) :
    rest m n ≤ 0.843*(wall n-wall l) + rest m l := by
  induction l, hh using Nat.le_induction with
  | base => simp
  | succ l h ih =>
    linarith only [ih (by omega),go_next (hn.trans h) (by omega : 2*l+1 ≤ m)]

end Grid

end Kondo
