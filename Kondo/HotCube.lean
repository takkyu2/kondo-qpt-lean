module

public import Kondo.HotDecay
public import Kondo.HotTc
public import Kondo.Coarse

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Hot

open Kondo.Flow

variable {V : Type} [Fintype V] {o : V → ℕ} {J : V → V → ℝ} {η : V → ℝ}
  {A X Y B : Op V} {ω : Op V →ₗ[ℝ] ℝ} {g u T h s r : ℝ} {m n : ℕ}
  {S R : Finset V} {i j : V}

open Tiling

theorem linear (hg : 0 ≤ g) (hu : 0 ≤ u) (hc : 3*g/4+u/2 ≤ 1)
    (ht : 512 ≤ T) (hh : 0 ≤ h) (hh' : h ≤ 1) (m : ℕ) :
    moment g u T h m ≤ h := by
  have l : Region (ordering _) (cubeJ m) cubeColor g u T h :=
    ⟨⟨ordering_injective _,cube_symm,cube_zero,fun i => (cube_abs i).le,hg,hu,hc⟩,
      (cube_bip m).1,ht,hh,hh'⟩
  rw [moment,div_le_iff₀ (Cubic.volume m),mul_comm h]
  exact le_trans (le_abs_self _) l.response

theorem quadratic (hg : 0 ≤ g) (hu : 0 ≤ u) (hc : 3*g/4+u/2 ≤ 1)
    (ht : 512 ≤ T) (hh : 0 < h) (hh' : h ≤ 1) :
    (freeBulk g u T 0-freeBulk g u T h)/h ≤ h := by
  have hp : 0 < T := by linarith
  rw [bulk_eq hg hu hp,bulk_eq hg hu hp,div_le_iff₀ hh]
  apply le_of_tendsto ((limit_law hp g u 0).sub (limit_law hp g u h))
  filter_upwards with m
  have hs := compare_field hp g u 0 h m
  rw [sub_zero] at hs
  linarith only [hs,mul_le_mul_of_nonneg_left (linear hg hu hc ht hh.le hh' m) hh.le]

theorem vanishing (hg : 0 ≤ g) (hu : 0 ≤ u) (hc : 3*g/4+u/2 ≤ 1)
    (ht : 512 ≤ T) : cubeMagnetization g u T = 0 := by
  have hp : 0 < T := by linarith
  refine le_antisymm ?_ (interval hg hu hp).1
  apply le_of_tendsto_of_tendsto (derivative hg hu hp) (nhdsWithin_le_nhds (s:=Set.Ioi 0))
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
    (gt_mem_nhds (by norm_num : (0:ℝ) < 1))] with h hh he
  exact quadratic hg hu hc ht hh (le_of_lt he)

end Hot

end Kondo
