module

public import Kondo.HotCube

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

/-- High-temperature absence and a nonempty bounded set of ordered
temperatures. The upper bound here is independent of g. -/
theorem cube_heat_bound (g u : ℝ) (hg : 0 ≤ g) (hu : 0 ≤ u) (hc : 3*g/4+u/2 ≤ 1) :
    (∀ T, 512 ≤ T → cubeMagnetization g u T = 0) ∧
    (u = 0 → 0 < g → g ≤ 1/2^62 → cubeTc g u ∈ Set.Icc (g^2/160) 512) := by
  have hh := fun (T : ℝ) (ht : 512 ≤ T) => Hot.vanishing hg hu hc ht
  refine ⟨hh,?_⟩
  rintro rfl hp hl
  have h : 0 < g^2/160 := by positivity
  exact ordered_boundary h (lt_of_lt_of_le (by norm_num) (Tiling.ordered hp hl h le_rfl)) hh

end Kondo
