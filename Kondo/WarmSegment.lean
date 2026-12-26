module

public import Kondo.WarmPair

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

def segment (A Y : Op V) (n k : ℕ) := trace ((A^(n-k+1)*Y)*(A^k*Y))

theorem insert (A Y : Op V) (m k : ℕ) :
    path A (A*Y) k m = trace ((A^(m+1)*Y)*(A^(k+1)*Y)) := by
  rw [path,pow_succ,pow_succ]
  conv_lhs =>
    rw [← Matrix.mul_assoc,trace_mul_comm]
  simp only [Matrix.mul_assoc]

theorem split_paths (A Y : Op V) (n : ℕ) :
    paths A (A*Y) n + trace (A^(n+1)*Y^2) = ∑ k ∈ range (n+1), segment A Y n k := by
  rw [sum_range_succ',paths]
  refine congrArg₂ (· + ·) ?_ ?_
  · apply sum_congr rfl
    intro k _
    rw [insert,segment,show n-1-k=n-(k+1) by omega]
  simp only [segment,Nat.sub_zero,pow_zero,one_mul,sq,Matrix.mul_assoc]

end Warm

end Kondo
