module

public import Kondo.WarmLimit
public import Kondo.QuadSlab
public import Kondo.QuadSlope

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

theorem rotate (X Y : Op V) (n : ℕ) :
    trace ((X*Y)^(n+1)) = trace ((Y*X)^(n+1)) := by
  have he : (X*Y)^n * X = X * (Y*X)^n := by
    induction n with
    | zero => simp
    | succ k ih =>
      rw [pow_succ,← Matrix.mul_assoc,ih,Matrix.mul_assoc,Matrix.mul_assoc,pow_succ]
  rw [pow_succ,← Matrix.mul_assoc,he,trace_mul_comm,← Matrix.mul_assoc,← pow_succ']

theorem rotate_step (o : V → ℕ) (hA : Aᵀ = A) (a : ℝ) (f : V → ℝ) (n : ℕ) :
    trace (slabStep o A a f ^ (n+1)) =
    trace ((slabHeat A (a/2) * slabHeat A (a/2) * slabCenter o A a f) ^ (n+1)) := by
  rw [slab_undress o hA,rotate,← Matrix.mul_assoc]

theorem quadratic (h : Quad P (1 : Op V) Y D) (A : Op V) :
    Quad (fun s => A * P s) A (A * Y) (A * D) := by
  simpa only [mul_one] using! h.sandwich A 1

theorem trace_cycle (A D : Op V) (n : ℕ) :
    trace (A * D * A^n) = trace (A^(n+1)*D) := by
  rw [trace_mul_comm,← Matrix.mul_assoc,← pow_succ]

end Warm

end Kondo
