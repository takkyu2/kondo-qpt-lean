module

public import Kondo.QuadSlope
public import Kondo.QuadExp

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

def first (A B : Op V) (n : ℕ) :=
  ∑ j ∈ range (n+1), A^(n-j)*B*A^j

def second (A B C : Op V) : ℕ → Op V :=
  Nat.rec (motive := fun _ => Op V) C
    (fun n D => A^(n+1)*C+first A B n*B+D*A)

theorem first_zero (A B : Op V) : first A B 0 = B := by simp [first]

theorem first_succ (A B : Op V) (n : ℕ) :
    first A B (n+1) = A^(n+1)*B + first A B n*A := by
  rw [first,first,sum_range_succ',Finset.sum_mul,add_comm]
  simp only [Nat.sub_zero,pow_zero,mul_one,Nat.succ_sub_succ_eq_sub,pow_succ A,
    Matrix.mul_assoc]

theorem second_succ (A B C : Op V) (n : ℕ) :
    second A B C (n+1) = A^(n+1)*C+first A B n*B+second A B C n*A := rfl

theorem powered (h : Quad P A B C) (n : ℕ) :
    Quad (fun s => P s ^ (n+1)) (A^(n+1)) (first A B n) (second A B C n) := by
  induction n with
  | zero =>
    rw [first_zero,show second A B C 0 = C from rfl]
    simpa using h
  | succ n ih =>
    rw [first_succ,second_succ,show (fun s => P s ^ (n+1+1)) =
      (fun s => P s ^ (n+1) * P s) by funext; rw [pow_succ],pow_succ A (n+1)]
    exact ih.mul h

end Warm

end Kondo
