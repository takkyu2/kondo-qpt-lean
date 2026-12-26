module

public import Kondo.MeshSpace
public import Kondo.MeshBond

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

theorem spatial_schur (m : ℕ) : schur (spatial m) ≤ 6 := by
  apply schur_bound (A := spatial m) (body_norm m)
  rw [spatial_sym]
  exact body_norm m

theorem fold_peak (m : ℕ) (d : Six) : Peak (spatial m * spatial m) (foldDiff m d) := by
  intro u v x h
  have hd (a : Six) : (u x+u (straight x a))^2 ≤
      2*(u x*(u x+u (straight x a))+v x*(v x+v (straight x a))) := by
    nlinarith only [h (straight x a),sq_nonneg (v x+v (straight x a))]
  rw [fold_vec,spatial_form,spatial_form,Finset.mul_sum,Finset.mul_sum,← sum_add_distrib,
    Finset.mul_sum]
  apply le_trans (hd d)
  exact single_le_sum (fun a _ => (sq_nonneg _).trans (hd a)) (mem_univ d)

theorem axis_bound {b : ℝ} {u : Cube m → ℝ} (x : Cube m)
    (h : ∀ (a : Axis) y, |(foldDiff m (a,true) *ᵥ u) y| ≤ b) :
    |(spatial m *ᵥ u) x| ≤ 3*b := by
  rw [spatial,body_vec]
  apply le_trans (Finset.abs_sum_le_sum_abs _ _)
  refine (sum_le_sum (g := fun _ => b) fun a _ => ?_).trans_eq (by simp [Axis])
  rw [abs_mul,abs_neg,gauge_abs,one_mul,add_comm]
  have hh := h a (step x (a,false))
  rwa [fold_vec,straight_back] at hh

end Mesh

end Kondo
