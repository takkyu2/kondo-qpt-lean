module

public import Kondo.CWalkSqueeze
public import Kondo.CWalkPartial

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

def evenWeight (n : ℕ) := raised 6 (2*n)

theorem even_nonneg (n : ℕ) (s : ℝ) : 0 ≤ evenWeight n s := by
  rw [evenWeight,← Nat.zero_add (2*n),← even_mul (by norm_num : (0:ℝ)<6)]
  exact mul_nonneg (sq_nonneg _) (mul_nonneg (weight_pos (by norm_num) _ _).le
    (weight_pos (by norm_num) _ _).le)

theorem even_squeeze (l : ℕ) (s : ℝ) :
    series μ evenWeight l s ≤ s^2*polyQ l s^2 ∧
    s^2*polyQ l s^2 ≤ series μ evenWeight (2*l) s := by
  refine CWalk.squeeze μ evenWeight (fun i => weight 6 (2*i) s) l μ_pos
    (fun i => (weight_pos (by norm_num) _ _).le) (sq_nonneg s) ?_
  intro i j
  rw [evenWeight,Nat.mul_add]
  exact even_mul (by norm_num) _ _ _

theorem raised_int {b : ℝ} (hb : 0 < b) (n : ℕ) : IntegrableOn (raised b n) (Ioi 0) :=
  (weight_int hb n).sub (weight_int hb (n+1))

theorem raised_integral {b : ℝ} (hb : 0 < b) (n : ℕ) :
    (∫ s in Ioi 0, raised b n s) = π/(4*√b)*(wall n/(n+1:ℝ)) := by
  unfold raised
  rw [integral_sub (weight_int hb n) (weight_int hb (n+1)),
    weight_integral hb,weight_integral hb,← mul_sub,wall_half]
  field_simp
  ring

end CWalk

end Kondo
