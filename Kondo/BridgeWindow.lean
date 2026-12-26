module

public import Kondo.QuartCube
public import Kondo.RepOrder

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

open Kondo.Flow

/-- On the entire indicated interval of exchanges at each fixed repulsion,
the low-temperature derivative is positive and the high-temperature
derivative vanishes. The ordered temperatures may form several components. -/
theorem cube_hubbard_window (u : ℝ) (hu : 0 ≤ u) (hu' : u ≤ 1/2^75) :
    8*u ≤ 1/2^72 ∧ ∀ g ∈ Set.Ioc (0:ℝ) (1/2^72), 8*u ≤ g →
      (∀ T : ℝ, 0 < T → T ≤ g^2/160 → 0.00012 ≤ cubeMagnetization g u T) ∧
      (∀ T : ℝ, 2^59*g^2 ≤ T → cubeMagnetization g u T = 0) ∧
      cubeTc g u ∈ Set.Icc (g^2/160) (2^59*g^2) := by
  refine ⟨by linarith only [hu'],?_⟩
  rintro g ⟨hg,hl⟩ hu8
  have hr : u ≤ g/8 := by linarith
  have d : Gas.Hub.LinearRegime g u := ⟨hg,hl,hu,hr⟩
  have ho := (cube_hubbard_order g u hg hl hu hr).2.1
  have ht : 0 < g^2/160 := by positivity
  exact ⟨ho,fun _ => d.upper,
    ordered_boundary ht (lt_of_lt_of_le (by norm_num) (ho _ ht le_rfl)) (fun _ => d.upper)⟩

end Kondo
