module

public import Kondo.QuartGibbs
public import Kondo.MeshFinish

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Gas.Hub

open Kondo.Flow

open Kondo.Wick Kondo.Gas

variable {g u T h σ τ : ℝ}

open Tiling

theorem linear_response (d : Screen g u σ τ) (ht : 0 < T)
    (hc : τ ≤ T) (p : ∀ m, FreeBound (cubeJ m) 8192 σ T)
    (hh : 0 < h) (hhg : h ≤ g^3) (m : ℕ) :
    moment g u T h m ≤ 2*h/g^3 := by
  have he : ∀ j : Cube m, |cubeColor j| ≤ 1 := fun j => unit_abs ((cube_bip m).1 j)
  have hs := total_response (ordering_injective _) cube_symm (cube_bip m) d ht hc (p m) he hh hhg
  have hz := moment_zero g u T m
  unfold moment magnetic at hz ⊢
  exact scaled_le hz (Cubic.volume m) hs

theorem quadratic_response (d : Screen g u σ τ) (ht : 0 < T)
    (hc : τ ≤ T) (p : ∀ m, FreeBound (cubeJ m) 8192 σ T)
    (hh : 0 < h) (hhg : h ≤ g^3) :
    (freeBulk g u T 0-freeBulk g u T h)/h ≤ 2*h/g^3 := by
  rw [bulk_eq d.pos.le d.nn ht,bulk_eq d.pos.le d.nn ht,div_le_iff₀ hh]
  apply le_of_tendsto ((limit_law ht g u 0).sub (limit_law ht g u h))
  filter_upwards with m
  have hs := compare_field ht g u 0 h m
  rw [sub_zero] at hs
  linarith only [hs,mul_le_mul_of_nonneg_left
    (linear_response d ht hc p hh hhg m) hh.le]

theorem no_order (d : Screen g u σ τ) (ht : 0 < T)
    (hc : τ ≤ T) (p : ∀ m, FreeBound (cubeJ m) 8192 σ T) :
    cubeMagnetization g u T = 0 := by
  refine le_antisymm ?_ (interval d.pos.le d.nn ht).1
  have hz : Tendsto (fun h : ℝ => 2*h/g^3) (𝓝[>] 0) (𝓝 0) := by
    have e : Tendsto (fun h : ℝ => h) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
    simpa using ((e.const_mul 2).div_const (g^3))
  apply le_of_tendsto_of_tendsto (derivative d.pos.le d.nn ht) hz
  have hg := d.pos
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
    (gt_mem_nhds (show 0 < g^3 by positivity))] with h hh he
  exact quadratic_response d ht hc p hh (le_of_lt he)

theorem upper (d : Weak g u) (ht : 2^84*g^2 ≤ T) : cubeMagnetization g u T = 0 := by
  have hg := d.pos
  have hp : 0 < T := lt_of_lt_of_le (by positivity) ht
  apply no_order d.screen hp
  · exact le_trans (le_of_eq (by unfold ceiling;norm_num)) ht
  exact Mesh.uniform_cube hp d.screen.band

theorem LinearRegime.upper (d : LinearRegime g u) (ht : 2^59*g^2 ≤ T) :
    cubeMagnetization g u T = 0 := by
  have hg := d.pos
  have hp : 0 < T := lt_of_lt_of_le (by positivity) ht
  exact no_order d.screen hp ht (Mesh.uniform_cube hp d.screen.band)

end Gas.Hub

end Kondo
