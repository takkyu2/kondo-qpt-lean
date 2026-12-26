module

public import Kondo.CubeBulk
public import Kondo.TileRight
public import Kondo.TileQ
public import Kondo.CubeFieldResponse

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Tiling

open Thermo

variable {V W D : Type} [Fintype V] [Fintype W] [Fintype D] {e : D × V ≃ W}
  {o p : V → ℕ} {J : V → V → ℝ} {η : V → ℝ} {A B : Op V}
  {g u h T : ℝ} {m n l : ℕ}

theorem bulk_eq (hg : 0 ≤ g) (hu : 0 ≤ u) (ht : 0 < T) (h : ℝ) :
    freeBulk g u T h = limit g u T h := by
  exact Tendsto.limUnder_eq (q_law hg hu ht h true)

theorem bulk_law (hg : 0 ≤ g) (hu : 0 ≤ u) (ht : 0 < T) (h : ℝ) (c : Bool) :
    Tendsto (freeBox g u T h c) atTop (𝓝 (freeBulk g u T h)) := by
  rw [bulk_eq hg hu ht]
  exact q_law hg hu ht h c

theorem derivative (hg : 0 ≤ g) (hu : 0 ≤ u) (ht : 0 < T) :
    Tendsto (fun h => (freeBulk g u T 0-freeBulk g u T h)/h)
      (𝓝[>] 0) (𝓝 (cubeMagnetization g u T)) := by
  apply tendsto_nhds_limUnder
  simp only [bulk_eq hg hu ht]
  exact ⟨_,from_right ht g u⟩

theorem interval (hg : 0 ≤ g) (hu : 0 ≤ u) (ht : 0 < T) :
    cubeMagnetization g u T ∈ Set.Icc (0:ℝ) (1/2) := by
  apply isClosed_Icc.mem_of_tendsto (derivative hg hu ht)
  filter_upwards [self_mem_nhdsWithin] with h hh
  simp only [bulk_eq hg hu ht]
  exact secant ht g u hh

theorem bulk_price (hg : 0 < g) (hl : g ≤ 1/2^62) (ht : 0 < T) (ht' : T ≤ g^2/160)
    (hh : 0 < h) : 0.00012*h ≤ freeBulk g 0 T 0-freeBulk g 0 T h := by
  refine ge_of_tendsto ((bulk_law hg.le le_rfl ht 0 true).sub
    (bulk_law hg.le le_rfl ht h true)) ?_
  filter_upwards [cube_field_response g hg hl h hh] with m hm
  simp only [freeBox,zero_smul,sub_zero,← sub_div]
  exact hm T ht ht' true

theorem ordered (hg : 0 < g) (hl : g ≤ 1/2^62) (ht : 0 < T) (ht' : T ≤ g^2/160) :
    0.00012 ≤ cubeMagnetization g 0 T := by
  apply ge_of_tendsto (derivative hg.le le_rfl ht)
  filter_upwards [self_mem_nhdsWithin] with h hh
  exact (le_div_iff₀ hh).mpr (bulk_price hg hl ht ht' hh)

end Tiling

end Kondo
