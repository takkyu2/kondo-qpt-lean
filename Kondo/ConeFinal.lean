module

public import Kondo.ConeMotion

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Pulse

open Choi Fold

variable {V : Type} [Fintype V] {o : V → ℕ} {J : V → V → ℝ}
  {A X Y : Op V} {g u a t r : ℝ}

/-- A row-summable envelope, uniform in both imaginary times. -/
theorem short_anti (o : V → ℕ) (J : V → V → ℝ) (g u : ℝ)
    (ho : Function.Injective o) (hj : ∀ i j, J i j = J j i) (hd : ∀ i, J i i = 0)
    (hu : 0 ≤ u) (hg : 0 ≤ g) (hb : 3*g/4+u/2 ≤ 1)
    (hw : ∀ i j, J i j ≠ 0 → 1 ≤ |J i j|) (hz : ∀ i, ∑ j, |J i j| ≤ 6) :
    let A := H o J g u
    (∀ i, ∑ j, fare J i j ≤ 2) ∧
    (∀ (x : ℝ), |x| ≤ 1/1024 → ∀ i, Cap (Slab.motion A (leg o i) x) (21/20)) ∧
    ∀ (x y : ℝ), |x| ≤ 1/1024 → |y| ≤ 1/1024 → ∀ i j,
      Cap (anti (Slab.motion A (leg o i) x) (Slab.motion A (leg o j) y)) (fare J i.1 j.1) := by
  have h := Slab.bare ho hj hd (by norm_num : (0:ℝ) ≤ 6) hz hg hu
    (show 2*6+(3*g/4+u/2) ≤ 13 by linarith)
  have hr (i : V) : ∑ j, (reach J i j : ℝ) ≤ 7 := (reach_weight hw hz i).trans (by norm_num)
  obtain ⟨L⟩ := Levels.exists_of_symm (H_trans o J g u hj)
  refine ⟨fare_row hr,fun x hx i => ray_bound L h ho i (by linarith),?_⟩
  intro x y hx hy i j
  exact motion_anti ho hj h hr (by linarith) (by linarith) i j

end Pulse

end Kondo
