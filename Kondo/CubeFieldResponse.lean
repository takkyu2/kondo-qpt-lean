module

public import Kondo.DemandScale
public import Kondo.DemandQuote
public import Kondo.CubeGrandOrder

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

/-- Uniform finite-volume pressure gain, for either particle-number convention.
A positive field is fixed before taking the volume limit. -/
theorem cube_field_response (g : ℝ) (hg : 0 < g) (hl : g ≤ 1/2^62) (h : ℝ) (hh : 0 < h) :
    ∀ᶠ m : ℕ in Filter.atTop, ∀ T : ℝ, 0 < T → T ≤ g^2/160 → ∀ c : Bool,
      let A := H (ordering _) (cubeJ m) g 0
      let F := fun B => -T*Real.log (partitionQ B T c)
      0.00012 * h ≤ (F A - F (A - h • M cubeColor)) / (Fintype.card (Cube m):ℝ) := by
  filter_upwards [cube_grand_order g hg hl,OrderingField.surface_price hh
    (show g ≤ 1 by linarith only [hl])] with m hm hs
  intro T ht ht' c
  have ht1 := (Cubic.range_T hg hl ht').trans (by linarith only [hl] : g/40 ≤ 1)
  exact OrderingField.quote (ordering_injective _) cube_symm (cube_bip m)
    hg.le (show (0:ℝ) ≤ 0 from le_rfl) ht hh c (hm T ht ht') (hs T ht ht1)

end Kondo
