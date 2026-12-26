module

public import Kondo.RouteFee
public import Kondo.RouteBounds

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

open CWalk Reverse

def coefE (z : Z) (n : ℕ) := W 0 n z / (6:ℝ)^n
def coefO (a : Axis) (z : Z) (n : ℕ) := X n a z / (7:ℝ)^n

theorem even_sum (z : Z) (s : ℝ) (l : ℕ) :
    series (coefE z) evenTerm l s ≤ even l z s ^ 2 := by
  have hp : (0:ℝ) < 6 := by norm_num
  have he : even l z s = s * ∑ i ∈ range l, coefE z i * CWalk.weight 6 i s := by
    rw [even,portion,Finset.mul_sum]
    refine sum_congr rfl fun i _ => ?_
    simp only [coefE,CWalk.weight,baseAt,div_pow,add_zero,pow_succ]
    field_simp
  rw [he,mul_pow]
  exact (CWalk.squeeze (coefE z) evenTerm (fun i => CWalk.weight 6 i s) l
    (fun i => div_nonneg (pos le_rfl _ _) (by positivity))
    (fun i => (weight_pos hp _ _).le) (sq_nonneg _) (even_mul hp s)).1

theorem odd_sum {z : Z} {a : Axis} (ha : 0 ≤ z a) (s : ℝ) (l : ℕ) :
    series (coefO a z) oddTerm l s ≤ odd l a z s ^ 2 := by
  have hp : (0:ℝ) < 7 := by norm_num
  have he : odd l a z s = ∑ i ∈ range l, coefO a z i * CWalk.weight 7 i s := by
    rw [odd,portion]
    refine sum_congr rfl fun i _ => ?_
    simp only [coefO,CWalk.weight,baseAt,div_pow,show (6:ℝ)+1=7 by norm_num,pow_succ]
    field_simp
  rw [he,← one_mul ((∑ i ∈ range l, coefO a z i * CWalk.weight 7 i s)^2)]
  exact (CWalk.squeeze (coefO a z) oddTerm (fun i => CWalk.weight 7 i s) l
    (fun i => div_nonneg (X_pos i ha) (by positivity))
    (fun i => (weight_pos hp _ _).le) zero_le_one (by
      intro i j
      rw [one_mul]
      exact odd_mul hp _ _ _)).1

end Routes

end Kondo
