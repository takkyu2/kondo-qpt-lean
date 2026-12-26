module

public import Kondo.WarmDouble

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Warm

open Pulse

variable {V : Type} [Fintype V] {P : ℝ → Op V} {A B C D X Y N : Op V}
  {o : V → ℕ} {η : V → ℝ} {n m k : ℕ} {a b c d u v x y τ T : ℝ}

def paths (A B : Op V) (n : ℕ) :=
  ∑ j ∈ range n, path A B j (n-1-j)

theorem halve (A B : Op V) (n : ℕ) :
    (∑ j ∈ range n, ((n:ℝ)-j)*path A B j (n-1-j)) = (n+1:ℝ)/2 * paths A B n := by
  let f (j : ℕ) := ((n:ℝ)-j)*path A B j (n-1-j)
  have ht : (∑ j ∈ range n, (f j+f (n-1-j))) = (n+1:ℝ)*paths A B n := by
    rw [paths,Finset.mul_sum]
    refine sum_congr rfl fun j hj => ?_
    rw [mem_range] at hj
    unfold f
    rw [show n-1-(n-1-j) = j by omega,path_symm A B (n-1-j),
      Nat.cast_sub (show j ≤ n-1 by omega),Nat.cast_sub (show 1 ≤ n by omega)]
    push_cast
    ring
  rw [sum_add_distrib,sum_range_reflect f] at ht
  change (∑ j ∈ range n, f j) = _
  linarith only [ht]

theorem two_trace (A B C : Op V) (n : ℕ) :
    trace (second A B C n) =
      (n+1:ℝ)*(trace (C*A^n)+paths A B n/2) := by
  have ht := two_sum A B C n 0
  simp only [pow_zero,mul_one,Nat.add_zero,halve] at ht
  rw [ht]
  ring

theorem trace_power (h : Quad P A B C) (n : ℕ) :
    Quad (fun s => trace (P s ^ (n+1))) (trace (A^(n+1)))
      (trace (first A B n)) ((n+1:ℝ)*(trace (C*A^n)+paths A B n/2)) := by
  rw [← two_trace]
  let f : Op V →ₗ[ℝ] ℝ := Matrix.traceLinearMap _ ℝ ℝ
  exact (powered h n).image f f.continuous_of_finiteDimensional

end Warm

end Kondo
