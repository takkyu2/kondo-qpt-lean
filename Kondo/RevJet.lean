module

public import Kondo.ReturnHoney

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Reverse

open Real Trinomial

variable {n k m i j : ℕ} {x y z : ℝ}

/-- First and second derivatives of a monomial, including degrees 0 and 1. -/
def one (n : ℕ) (x : ℝ) := (n:ℝ)*x^(n-1)
def two (n : ℕ) (x : ℝ) := (n:ℝ)*(n-1:ℝ)*x^(n-2)

theorem one_step (n : ℕ) (x : ℝ) :
    one (n+1) x = x*one n x + x^n := by
  cases n <;> simp [one,pow_succ]
  ring

theorem two_step (n : ℕ) (x : ℝ) :
    two (n+1) x = x*two n x + 2*one n x := by
  rcases n with _|_|n <;> simp [one,two,pow_succ] <;> ring

def p (x : ℝ) := x*(1-x)*(1-9*x)
def dp (x : ℝ) := 1-20*x+27*x^2
def jet (x a b c : ℝ) := (9*x-3)*a + dp x*b + p x*c

/-- Apply the honeycomb moment identity to x^i (1-x)^j. -/
def node (i j : ℕ) (x : ℝ) :=
  jet x (x^i*(1-x)^j) (one i x*(1-x)^j-x^i*one j (1-x))
    (two i x*(1-x)^j-2*one i x*one j (1-x)+x^i*two j (1-x))

theorem node_step (i j : ℕ) (x : ℝ) :
    node i (j+1) x = node i j x - node (i+1) j x := by
  simp only [node,one_step,two_step,pow_succ,jet]
  ring

end Reverse

end Kondo
