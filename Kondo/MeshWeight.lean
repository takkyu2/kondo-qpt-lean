module

public import Kondo.MeshInverse

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Mesh

open Kondo.Flow

variable {m n : ℕ} {dt T s : ℝ} {E : Levels (oneBody (cubeJ m))}

def weight (e : ℝ) := 1 + (e^2)⁻¹

theorem weight_nonneg (e : ℝ) : 0 ≤ weight e := by unfold weight;positivity

theorem weight_abs {e : ℝ} (he : e ≠ 0) : 1 / |e| ≤ weight e := by
  unfold weight
  rw [← sq_abs]
  field_simp
  nlinarith [sq_nonneg (|e|-1)]

theorem weight_row (E : Levels (oneBody (cubeJ m))) (x : Cube m) :
    ∑ k, weight (E.e k)*E.U x k ^ 2 ≤ 4 := by
  have he := orth_rows E x x
  rw [ite_eq_left rfl] at he
  simp only [← sq] at he
  simp only [weight,add_mul,one_mul,sum_add_distrib,he]
  linarith only [inverse_cost E x]

theorem weight_cross (E : Levels (oneBody (cubeJ m))) (x y : Cube m) :
    ∑ k, |E.U x k| * |E.U y k| * weight (E.e k) ≤ 4 := by
  have hh : 2 * (∑ k, |E.U x k| * |E.U y k| * weight (E.e k)) ≤
      (∑ k, weight (E.e k)*E.U x k ^ 2) + ∑ k, weight (E.e k)*E.U y k ^ 2 := by
    rw [Finset.mul_sum,← sum_add_distrib]
    refine sum_le_sum fun k _ => ?_
    have h := mul_nonneg (weight_nonneg (E.e k)) (sq_nonneg (|E.U x k|-|E.U y k|))
    rw [sub_sq,sq_abs,sq_abs] at h
    linarith only [h]
  linarith only [hh,weight_row E x,weight_row E y]

end Mesh

end Kondo
