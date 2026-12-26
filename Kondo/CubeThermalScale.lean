module

public import Kondo.MeshFinish

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

open Kondo.Flow

/-- An explicit two-sided RKKY scale for the upper endpoint of the ordered
temperatures on the π-flux cubic lattice. No interval or uniqueness assumption
on the ordered set is needed. -/
theorem cube_thermal_scale (g : ℝ) (hg : 0 < g) (hg' : g ≤ 1) :
    (∀ T, 2^84*g^2 ≤ T → cubeMagnetization g 0 T = 0) ∧
    (g ≤ 1/2^62 → cubeTc g 0 ∈ Set.Icc (g^2/160) (2^84*g^2)) := by
  have hu := fun (T : ℝ) (ht : 2^84*g^2 ≤ T) => Mesh.upper hg hg' ht
  refine ⟨hu,fun hl => ?_⟩
  have h : 0 < g^2/160 := by positivity
  exact ordered_boundary h (lt_of_lt_of_le (by norm_num) (Tiling.ordered hg hl h le_rfl)) hu

end Kondo
