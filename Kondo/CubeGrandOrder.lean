module

public import Kondo.WindowGrand
public import Kondo.WindowNormalize

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

/-- Squared staggered localized spin per site in the symmetric thermal trace.
The same box threshold works down to arbitrarily small positive temperature. -/
theorem cube_grand_order (g : ℝ) (hg : 0 < g) (hl : g ≤ 1/2^62) :
    ∀ᶠ m : ℕ in Filter.atTop, ∀ T : ℝ, 0 < T → T ≤ g^2/160 →
      let ω := gibbs (H (ordering _) (cubeJ m) g 0) T false
      0.0004 ≤ ω (M cubeColor * M cubeColor) / (Fintype.card (Cube m):ℝ)^2 := by
  have hd : 0 < g/20 := by positivity
  have hu : g/20 ≤ 1/10^15 := by linarith only [hl]
  filter_upwards [CWalk.large hd hu] with m hm
  intro T ht ht'
  exact Window.normalized (Window.grand hm hg hl ht ht')

end Kondo
