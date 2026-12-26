module

public import Kondo.TileBulk

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

/-- Free energy density and the negative right derivative at zero staggered field.
Both ensembles have the same thermodynamic functions. -/
theorem cube_spontaneous (g u T : ℝ) (hg : 0 ≤ g) (hu : 0 ≤ u) (ht : 0 < T) :
    (∀ h c, Tendsto (freeBox g u T h c) atTop (𝓝 (freeBulk g u T h))) ∧
    Tendsto (fun h => (freeBulk g u T 0-freeBulk g u T h)/h)
      (𝓝[>] 0) (𝓝 (cubeMagnetization g u T)) ∧
    cubeMagnetization g u T ∈ Set.Icc (0:ℝ) (1/2) ∧
    (u = 0 → 0 < g → g ≤ 1/2^62 → T ≤ g^2/160 → 0.00012 ≤ cubeMagnetization g u T) := by
  refine ⟨Tiling.bulk_law hg hu ht,Tiling.derivative hg hu ht,Tiling.interval hg hu ht,?_⟩
  rintro rfl hp hl ht'
  exact Tiling.ordered hp hl ht ht'

end Kondo
