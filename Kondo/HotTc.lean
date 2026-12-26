module

public import Kondo.CubeSpontaneous

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

/-- Upper endpoint of the set of strictly positive temperatures with
spontaneous staggered localized-spin magnetization. -/
def cubeTc (g u : ℝ) := sSup {T : ℝ | 0 < T ∧ 0 < cubeMagnetization g u T}

theorem ordered_boundary {g u a b : ℝ} (ha : 0 < a)
    (hl : 0 < cubeMagnetization g u a) (hu : ∀ T, b ≤ T → cubeMagnetization g u T = 0) :
    cubeTc g u ∈ Set.Icc a b := by
  let S := {T : ℝ | 0 < T ∧ 0 < cubeMagnetization g u T}
  have hs : a ∈ S := ⟨ha,hl⟩
  have h : b ∈ upperBounds S := by
    intro T ht
    exact le_of_not_gt fun hb => ht.2.ne' (hu T hb.le)
  exact ⟨le_csSup ⟨b,h⟩ hs,csSup_le ⟨_,hs⟩ h⟩

end Kondo
