module

public import Kondo.SignRatio
public import Kondo.SignValue
public import Kondo.Color

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo


/-- Symmetric and half-filled traces on the same box, including the repulsive case. -/
theorem cube_thermal_sign (m : ℕ) (g u T : ℝ) (hg : 0 ≤ g) (hu : 0 ≤ u) (ht : 0 < T) :
    let A := H (ordering _) (cubeJ m) g u
    partitionQ A T false ≤ (Fintype.card (Cube m) + 1 : ℝ) * partitionQ A T true ∧
    ∀ c i j, 0 ≤ cubeColor i * cubeColor j * zz (gibbs A T c) i j := by
  exact ⟨SpinSign.bound (ordering_injective _) cube_symm (cube_bip m) hg hu ht,
    SpinSign.pair (ordering_injective _) cube_symm (cube_bip m) hg hu ht⟩

end Kondo
