module

public import Kondo.RepBulk
public import Kondo.CubeHeatBound

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

open Kondo.Flow

/-- Repulsive half-filled cubic boxes. This includes each fixed positive
u up to 2⁻⁷⁵ on the interval 8u ≤ g ≤ 2⁻⁷². The inequality on u is imposed
at the endpoint and the repulsion stays fixed throughout the interpolation. -/
theorem cube_hubbard_order (g u : ℝ) (hg : 0 < g) (hl : g ≤ 1/2^72) (hu : 0 ≤ u) (hu' : u ≤ g/8) :
    (∀ᶠ m : ℕ in Filter.atTop, ∀ T : ℝ, 0 < T → T ≤ g^2/160 →
      let ω := gibbs (H (ordering _) (cubeJ m) g u) T false
      0.0004 ≤ ω (M cubeColor * M cubeColor) / (Fintype.card (Cube m):ℝ)^2) ∧
    (∀ T : ℝ, 0 < T → T ≤ g^2/160 → 0.00012 ≤ cubeMagnetization g u T) ∧
    cubeTc g u ∈ Set.Icc (g^2/160) 512 := by
  have hm := fun (T : ℝ) (ht : 0 < T) (ht' : T ≤ g^2/160) => Rep.ordered hg hl hu hu' ht ht'
  have ht : 0 < g^2/160 := by positivity
  refine ⟨Rep.large hg hl hu hu',hm,ordered_boundary ht ?_ ?_⟩
  · exact lt_of_lt_of_le (by norm_num) (hm _ ht le_rfl)
  exact (cube_heat_bound g u hg.le hu (by linarith only [hl,hu'])).1

end Kondo
