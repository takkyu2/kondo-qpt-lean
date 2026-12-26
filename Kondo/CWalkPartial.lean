module

public import Kondo.CWalkGeom

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace CWalk

open DOS Real Reverse MeasureTheory Set
open scoped ComplexConjugate

variable {m n l i j r N : ℕ} {s d g : ℝ}

def value (l : ℕ) := ∑ j ∈ range l, μ j * wall (2*j)

theorem μ_pos (j : ℕ) : 0 ≤ μ j := by
  have he := wall_pos j
  unfold μ Trinomial.back Trinomial.loops Trinomial.paths Trinomial.bin
  positivity

theorem partial_pos (l : ℕ) (s : ℝ) : 0 ≤ polyQ l s :=
  sum_nonneg fun j _ => mul_nonneg (μ_pos j) (weight_pos (by norm_num : (0:ℝ)<6) _ _).le

theorem partial_int (l : ℕ) : IntegrableOn (polyQ l) (Ioi 0) :=
  integrable_finsetSum _ fun j _ => (weight_int (by norm_num : (0:ℝ)<6) _).const_mul _

theorem partial_integral (l : ℕ) :
    (∫ s in Ioi 0, polyQ l s) = π/(2*√6)*value l := by
  have hp : (0:ℝ) < 6 := by norm_num
  simp only [polyQ,integral_finsetSum _ (fun i _ => (weight_int hp (2*i)).const_mul (μ i)),
    integral_const_mul,weight_integral hp,value,Finset.mul_sum]
  exact sum_congr rfl fun _ _ => by ring

end CWalk

end Kondo
