module

public import Kondo.TableGibbs
public import Kondo.HotCube

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Gas

open Kondo.Flow

variable {g h B T : ℝ}

open Tiling

theorem unit_abs {a : ℝ} (ha : a*a=1) : |a| ≤ 1 := by
  rw [abs_le]
  constructor <;> nlinarith

theorem scaled_le {x y N b : ℝ} (he : y/N=0) (hn : 0<N) (hb : x-y ≤ N*b) : x/N ≤ b := by
  rw [← sub_zero (x/N),← he,← sub_div,div_le_iff₀ hn,mul_comm b]
  exact hb

theorem linear_response (hg : 0 < g) (hg' : g ≤ 1) (hB : 1 ≤ B) (ht : 0 < T)
    (hc : ceiling B*g^2 ≤ T) (p : ∀ m, FreeBound (cubeJ m) B (band B g) T)
    (hh : 0 < h) (hhg : h ≤ g^3) (m : ℕ) :
    moment g 0 T h m ≤ 2*h/g^3 := by
  have he : ∀ j : Cube m, |cubeColor j| ≤ 1 := fun j => unit_abs ((cube_bip m).1 j)
  have hs := total_response (ordering_injective _) cube_symm hg hg' hB ht hc (p m) he hh hhg
  have hz := moment_zero g 0 T m
  unfold moment magnetic at hz ⊢
  exact scaled_le hz (Cubic.volume m) hs

theorem quadratic_response (hg : 0 < g) (hg' : g ≤ 1) (hB : 1 ≤ B) (ht : 0 < T)
    (hc : ceiling B*g^2 ≤ T) (p : ∀ m, FreeBound (cubeJ m) B (band B g) T)
    (hh : 0 < h) (hhg : h ≤ g^3) :
    (freeBulk g 0 T 0-freeBulk g 0 T h)/h ≤ 2*h/g^3 := by
  rw [bulk_eq hg.le le_rfl ht,bulk_eq hg.le le_rfl ht,div_le_iff₀ hh]
  apply le_of_tendsto ((limit_law ht g 0 0).sub (limit_law ht g 0 h))
  filter_upwards with m
  have hs := compare_field ht g 0 0 h m
  rw [sub_zero] at hs
  linarith only [hs,mul_le_mul_of_nonneg_left
    (linear_response hg hg' hB ht hc p hh hhg m) hh.le]

theorem no_order (hg : 0 < g) (hg' : g ≤ 1) (hB : 1 ≤ B) (ht : 0 < T)
    (hc : ceiling B*g^2 ≤ T) (p : ∀ m, FreeBound (cubeJ m) B (band B g) T) :
    cubeMagnetization g 0 T = 0 := by
  refine le_antisymm ?_ (interval hg.le le_rfl ht).1
  have hz : Tendsto (fun h : ℝ => 2*h/g^3) (𝓝[>] 0) (𝓝 0) := by
    have e : Tendsto (fun h : ℝ => h) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
    simpa using ((e.const_mul 2).div_const (g^3))
  apply le_of_tendsto_of_tendsto (derivative hg.le le_rfl ht) hz
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
    (gt_mem_nhds (show 0 < g^3 by positivity))] with h hh he
  exact quadratic_response hg hg' hB ht hc p hh (le_of_lt he)

end Gas

end Kondo
