module

public import Kondo.RouteIteration
public import Kondo.CWalkWeight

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

def portion (s q : ℝ) (h : ℕ → Z → ℝ) (n : ℕ) (z : Z) :=
  ∑ j ∈ range n, h j z / (s^2+(6+q))^(j+1)

def Evolves (q : ℝ) (h : ℕ → Z → ℝ) := ∀ i z, h (i+1) z = stepOp q (h i) z

variable {h : ℕ → Z → ℝ}

theorem next_sum (s q : ℝ) (n : ℕ) (hh : Evolves q h) (z : Z) :
    portion s q h (n+1) z =
      (h 0 z + stepOp q (portion s q h n) z)/(s^2+(6+q)) := by
  rw [portion,sum_range_succ',stepOp]
  simp only [portion,Nat.zero_add,pow_one,Finset.mul_sum,← sum_add_distrib]
  rw [sum_comm (s := univ),add_div,add_comm]
  congr 1
  rw [← sum_add_distrib,Finset.sum_div]
  refine sum_congr rfl fun i _ => ?_
  rw [hh i z,stepOp,← mul_div_assoc,
    show (∑ a, (h i (z+E a) / (s^2+(6+q))^(i+1) + h i (z-E a) / (s^2+(6+q))^(i+1))) = (∑ a, (h i (z+E a) + h i (z-E a))) / (s^2+(6+q))^(i+1) by simp only [Finset.sum_div,add_div],← add_div,div_div,pow_succ _ (i+1)]

end Routes

end Kondo
