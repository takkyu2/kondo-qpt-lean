module

public import Kondo.MeshSchur
public import Kondo.Coarse
public import Kondo.PiWalk

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Mesh

open Kondo.Flow

open Conduct
variable {m : ℕ} {x : Cube m} {d : Six}

theorem body_norm (m : ℕ) : ‖oneBody (cubeJ m)‖ ≤ 6 := by
  apply from_rows (by norm_num)
  intro i
  simpa [oneBody] using (cube_abs i).le

theorem body_vec (u : Cube m → ℝ) (x : Cube m) :
    (oneBody (cubeJ m) *ᵥ u) x =
      ∑ a : Axis, -gauge x a * (u (step x (a,true)) + u (step x (a,false))) := by
  simp only [oneBody,cubeJ,bonds,Matrix.mulVec,dotProduct,of_apply,← Finset.sum_neg_distrib,
    Finset.sum_mul]
  rw [sum_comm,Fintype.sum_prod_type]
  simp [mul_add,add_comm]

theorem straight_back (x : Cube m) (a : Axis) :
    straight (step x (a,false)) (a,true) = step x (a,true) := by
  have he : step (step x (a,false)) (a,true) = x := back x (a,false)
  rw [straight,he]

theorem gauge_abs (x : Cube m) (a : Axis) : |gauge x a| = 1 := by
  rw [← Real.sqrt_sq_eq_abs,sq,gauge_sq,Real.sqrt_one]

end Mesh

end Kondo
