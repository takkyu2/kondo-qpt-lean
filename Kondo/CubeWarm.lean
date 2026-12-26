module

public import Kondo.WarmEdges

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo


/-- Positive-temperature mixed infrared bound for the symmetric grand canonical state.
The cell size can be chosen by `Warm.grid` for every positive temperature. -/
theorem cube_thermal_mixed (m n : ℕ) (g u a T : ℝ) (hg : 0 < g) (hu : 0 ≤ u)
    (hb : 3*g/4+u/2 ≤ 1) (ha : 0 < a) (hl : a ≤ 1/512) (hp : (n+1:ℝ)*a*T = 1) :
    Slab.thermal (ordering _) (cubeJ m) cubeColor (H (ordering _) (cubeJ m) g u) a T := by
  exact Warm.edges_ir (ordering_injective (Cube m)) cube_symm cube_zero hu hg hb
    (fun _ _ h => (Pulse.cube_unit _ _ h).ge) (fun i => (cube_abs i).le) ha hl hp
    (cube_finite m g u hg hu) (cube_bip m).1 Pulse.cube_rows
    (Pulse.cube_trace (ordering_injective _) g u ha (Nat.succ_ne_zero _))

end Kondo
