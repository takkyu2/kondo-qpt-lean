module

public import Kondo.RepLow
public import Kondo.CWalkFilter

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

theorem Region.infrared (h : Region (cubeJ m) g u ℓ) (hs : CWalk.Size m (g/20))
    (ht : 0 < T) (ht' : T ≤ g^2/160) (ha : Cell T a) :
    let t := magnet (thermal m g u T)
    (∑ k, Cubic.low screen (g/20) a k * t k) ≤ t 0 + 0.000575*(Fintype.card (Cube m):ℝ) := by
  have hc : 0.112 ≤ strength m (g/20) a := by
    unfold strength
    linarith only [ha.small,hs.mass.1]
  have hu : a/8 ≤ kernel m (g/20) 0 :=
    le_trans (by linarith [ha.small]) (Dimer.cube_self m h.mid.1 (by linarith [hs.small]) 0)
  have hz : screen (0 : Cube m) = 1 := by rw [screen,walk_zero,one_pow]
  have hn (k : Cube m) : 0 ≤ screen k := pow_nonneg (walk_bound k).1 _
  have hh := h.integrate ht ht' ha hc hu hz hn (walk_stable m length)
  have hb := screen_bill hs.box
  rw [τ,div_le_iff₀ (volume m)] at hb
  dsimp only at hh ⊢
  apply (mul_le_mul_iff_right₀ (show 0 < strength m (g/20) a/2 by linarith)).mp
  have hv := (volume m).le
  linarith only [hb,hh,hv,mul_le_mul_of_nonneg_right hc hv]

end Rep

end Kondo
