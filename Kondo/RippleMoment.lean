module

public import Kondo.RippleGibbs
public import Kondo.QuartCube

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Gas.Hub

open Kondo.Flow

open Kondo.Wick Kondo.Gas

open Tiling

variable {g u T σ δ h : ℝ}

theorem Calm.moment (d : Calm g u T σ δ) (hh : 0 < h) (hl : h ≤ δ*T/128) (m : ℕ) :
    moment g u T h m ≤ 256*h/T := by
  have he : ∀ j : Cube m, |cubeColor j| ≤ 1 := fun j => unit_abs ((cube_bip m).1 j)
  have hs := Calm.total (ordering_injective _) cube_symm (cube_bip m) d d.temp
    (Mesh.uniform_cube d.temp d.spos m) he hh hl
  have hz := moment_zero g u T m
  unfold Tiling.moment magnetic at hz ⊢
  exact scaled_le hz (Cubic.volume m) hs

theorem Calm.pressure (d : Calm g u T σ δ) (hh : 0 < h) (hl : h ≤ δ*T/128) (m : ℕ) :
    Tiling.density g u T 0 m - Tiling.density g u T h m ≤ (256*h/T)*h := by
  have hs := compare_field d.temp g u 0 h m
  rw [sub_zero] at hs
  linarith only [hs,mul_le_mul_of_nonneg_left (d.moment hh hl m) hh.le]

theorem Calm.bulk (d : Calm g u T σ δ) (hh : 0 < h) (hl : h ≤ δ*T/128) :
    (freeBulk g u T 0-freeBulk g u T h)/h ≤ 256*h/T := by
  rw [bulk_eq d.pos.le d.nn d.temp,bulk_eq d.pos.le d.nn d.temp,div_le_iff₀ hh]
  exact le_of_tendsto ((limit_law d.temp g u 0).sub (limit_law d.temp g u h))
    (Eventually.of_forall (d.pressure hh hl))

theorem Calm.zero (d : Calm g u T σ δ) : cubeMagnetization g u T = 0 := by
  refine le_antisymm ?_ (interval d.pos.le d.nn d.temp).1
  have hz : Tendsto (fun h : ℝ => 256*h/T) (𝓝[>] 0) (𝓝 0) := by
    have e : Tendsto (fun h : ℝ => h) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
    simpa using ((e.const_mul 256).div_const T)
  apply le_of_tendsto_of_tendsto (derivative d.pos.le d.nn d.temp) hz
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
    (gt_mem_nhds d.range)] with h hh he
  exact d.bulk hh (le_of_lt he)

end Gas.Hub

end Kondo
