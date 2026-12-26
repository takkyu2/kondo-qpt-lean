module

public import Kondo.Inward
public import Kondo.Reduction
public import Kondo.HoneyOrbit
public import Kondo.CubeOrbit
public import Kondo.Color

@[expose] public section

noncomputable section

open Classical Matrix Finset

namespace Kondo


theorem honey_uniform (g u : ℝ) (hg : 9 ≤ g) (hu : 0 ≤ u) (L : ℕ) :
    Insulator (H (ordering _) (honeyJ L) g u) (g-177/20) u := by
  have h : Setting Tariff.honey (ordering _) (honeyJ L) honeyStep honeyColor g u :=
    ⟨honey_shell L,Tariff.honey_valid,ordering_injective _,by simp [Tariff.honey],
      honey_bip L,by norm_num [Tariff.honey]; exact hg,hu⟩
  rw [show g-177/20 = g-Tariff.honey.z*(59/20) by norm_num [Tariff.honey]]
  exact h.gap

theorem cube_uniform (g u : ℝ) (hg : 18 ≤ g) (hu : 0 ≤ u) (m : ℕ) :
    Insulator (H (ordering _) (cubeJ m) g u) (g-177/10) u := by
  have h : Setting Tariff.cube (ordering _) (cubeJ m) step cubeColor g u :=
    ⟨cube_shell m,Tariff.cube_valid,ordering_injective _,by simp [Tariff.cube,Axis],
      cube_bip m,by norm_num [Tariff.cube]; exact hg,hu⟩
  rw [show g-177/10 = g-Tariff.cube.z*(59/20) by norm_num [Tariff.cube]]
  exact h.gap

theorem honey_decay (g u : ℝ) (hg : 9 ≤ g) (hu : 0 ≤ u) :
    SpinDecay Honey honeyMod (fun L => H (ordering _) (honeyJ L) g u) (g/(16*(g-177/20))) := by
  apply decay_of_gap _ _ honey_separates
  exact fun n _ h => gap_row _ _ g honey_symm (by linarith) (honey_uniform g u hg hu n) h

theorem cube_decay (g u : ℝ) (hg : 18 ≤ g) (hu : 0 ≤ u) :
    SpinDecay Cube cubeMod (fun m => H (ordering _) (cubeJ m) g u) (g/(16*(g-177/10))) := by
  apply decay_of_gap _ _ cube_separates
  exact fun n _ h => gap_row _ _ g cube_symm (by linarith) (cube_uniform g u hg hu n) h

end Kondo
