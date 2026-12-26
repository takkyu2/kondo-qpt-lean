module

public import Kondo.RevIntSum
public import Kondo.ReturnSum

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

open Trinomial (loops paths loop_rec)

def routes (n : ℕ) := ∑ k ∈ range (n+1), (n.choose k)^2 * ((2*k).choose k)

theorem routes_cast (n : ℕ) : (routes n : ℝ) = loops n := by
  simp [routes,loops,paths,Trinomial.bin]

theorem route_step (n : ℕ) :
    (n+2)^2 * routes (n+2) + 9*(n+1)^2 * routes n =
      (10*(n+2)*(n+1)+3)*routes (n+1) := by
  have h : ((n:ℝ)+2)^2 * routes (n+2) + 9*(n+1:ℝ)^2 * routes n =
      (10*((n:ℝ)+2)*(n+1)+3)*routes (n+1) := by
    simp only [routes_cast]
    linarith only [loop_rec n]
  exact_mod_cast h

def next (n a b : ℕ) :=
  ((10*(n+2)*(n+1)+3)*b - 9*(n+1)^2*a)/(n+2)^2

def duo : ℕ → ℕ × ℕ :=
  Nat.rec (motive := fun _ => ℕ × ℕ) (1,3) (fun n a => (a.2,next n a.1 a.2))

theorem duo_succ (n : ℕ) : duo (n+1) = ((duo n).2,next n (duo n).1 (duo n).2) := rfl

theorem duo_eq (n : ℕ) : duo n = (routes n,routes (n+1)) := by
  induction n with
  | zero => decide +kernel
  | succ n ih =>
    rw [duo_succ,ih]
    simp only [next,← route_step,Nat.add_sub_cancel]
    rw [Nat.mul_div_cancel_left _ (by positivity)]

def closed (n : ℕ) := (duo n).1 * cb n

theorem closed_cast (n : ℕ) :
    (closed n : ℝ) = loops n * cb n := by
  rw [closed,duo_eq,Nat.cast_mul,routes_cast]

end CWalk

end Kondo
