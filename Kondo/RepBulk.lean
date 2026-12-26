module

public import Kondo.RepGrand
public import Kondo.TileBulk

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Rep

open Kondo.Flow

open Kondo.Cubic Diffusion

variable {m : ℕ} {g u T a ℓ : ℝ} {w : Cube m → ℝ}

open Tiling

theorem field_gain {h : ℝ} (hg : 0 < g) (hl : g ≤ 1/2^72)
    (hu : 0 ≤ u) (hu' : u ≤ g/8) (hh : 0 < h) :
    ∀ᶠ m : ℕ in atTop, ∀ T : ℝ, 0 < T → T ≤ g^2/160 → ∀ c : Bool,
      0.00012 * h ≤ freeBox g u T 0 c m - freeBox g u T h c m := by
  filter_upwards [large hg hl hu hu',OrderingField.surface_price hh
    (show g ≤ 1 by linarith only [hl])] with m hm hs
  intro T ht ht' c
  have ht1 := (range_T hg (hl.trans (by norm_num)) ht').trans (by linarith only [hl] : g/40 ≤ 1)
  simp only [freeBox,zero_smul,sub_zero,← sub_div]
  exact OrderingField.quote (ordering_injective _) cube_symm (cube_bip m)
    hg.le hu ht hh c (hm T ht ht') (hs T ht ht1)

theorem ordered (hg : 0 < g) (hl : g ≤ 1/2^72) (hu : 0 ≤ u) (hu' : u ≤ g/8)
    (ht : 0 < T) (ht' : T ≤ g^2/160) :
    0.00012 ≤ cubeMagnetization g u T := by
  apply ge_of_tendsto (derivative hg.le hu ht)
  filter_upwards [self_mem_nhdsWithin] with h hh
  apply (le_div_iff₀ hh).mpr
  refine ge_of_tendsto ((bulk_law hg.le hu ht 0 true).sub
    (bulk_law hg.le hu ht h true)) ?_
  filter_upwards [field_gain hg hl hu hu' hh] with m hm
  exact hm T ht ht' true

end Rep

end Kondo
