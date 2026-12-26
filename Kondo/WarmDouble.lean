module

public import Kondo.WarmFirst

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

def path (A B : Op V) (k m : ℕ) := trace ((B*A^k)*(B*A^m))

theorem path_symm (A B : Op V) (k m : ℕ) : path A B k m = path A B m k :=
  trace_mul_comm _ _

theorem one_sum (A B : Op V) (n m : ℕ) :
    trace ((first A B n*B)*A^m) = ∑ j ∈ range (n+1), path A B j (n-j+m) := by
  simp only [first,Finset.sum_mul,trace_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [path,pow_add,show A^(n-j)*A^m = A^m*A^(n-j) by rw [← pow_add,← pow_add,add_comm]]
  simp only [Matrix.mul_assoc]
  rw [trace_mul_comm (A^(n-j))]
  simp only [Matrix.mul_assoc]

theorem two_sum (A B C : Op V) (n m : ℕ) :
    trace (second A B C n * A^m) =
      (n+1:ℝ)*trace (C*A^(n+m)) +
      ∑ j ∈ range n, ((n:ℝ)-j)*path A B j (n-1-j+m) := by
  induction n generalizing m with
  | zero => rw [show second A B C 0 = C from rfl]; simp
  | succ n ih =>
    have ht : trace (A^(n+1)*C*A^m) = trace (C*A^(n+1+m)) := by
      rw [Matrix.mul_assoc,trace_mul_comm,Matrix.mul_assoc,← pow_add,add_comm m]
    rw [second_succ,add_mul,add_mul,trace_add,trace_add,ht,one_sum,
      Matrix.mul_assoc (second A B C n),← pow_succ',ih,Nat.succ_sub_one,
      show n+(m+1)=n+1+m by omega]
    rw [sum_range_succ,sum_range_succ (fun j => ((↑(n+1:ℕ):ℝ)-j)*path A B j (n-j+m))]
    have he : (∑ j ∈ range n, ((↑(n+1:ℕ):ℝ)-j)*path A B j (n-j+m)) =
        (∑ j ∈ range n, path A B j (n-j+m)) +
        ∑ j ∈ range n, ((n:ℝ)-j)*path A B j (n-1-j+(m+1)) := by
      rw [← sum_add_distrib]
      refine sum_congr rfl fun j hj => ?_
      rw [mem_range] at hj
      rw [show n-1-j+(m+1)=n-j+m by omega]
      push_cast
      ring
    rw [he]
    push_cast
    ring

end Warm

end Kondo
