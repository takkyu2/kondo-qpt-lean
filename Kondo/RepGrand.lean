module

public import Kondo.RepInfrared
public import Kondo.RepMinor
public import Kondo.CubeGrandOrder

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

theorem measure_cube (h : Region (cubeJ m) g u ℓ) (ht : 0 < T) (ht' : T ≤ g^2/160) :
    Window.MeasureBound (thermal m g u T) g T (24/10^18*(Fintype.card (Cube m):ℝ)) := by
  have hg := h.pos
  have htg := range_T hg (h.small_g.trans (by norm_num)) ht'
  intro x f v hx hr
  exact measure h (ordering_injective _) cube_symm (cube_bip m) ht htg
    (Thermo.cube m h.mid.1 (by positivity)) (cube_eigen m h.mid.1) hx hr

theorem grand (hs : CWalk.Size m (g/20)) (h : Region (cubeJ m) g u ℓ)
    (ht : 0 < T) (ht' : T ≤ g^2/160) :
    0.0004 * (Fintype.card (Cube m):ℝ) ≤ magnet (thermal m g u T) 0 := by
  have hg := h.pos
  have ht1 : T ≤ 1 := (range_T hg (h.small_g.trans (by norm_num)) ht').trans
    (by linarith only [h.small_g])
  obtain ⟨a,ha⟩ := Cubic.choose ht ht1
  have hw : State (thermal m g u T) := FilterSpin.grand_state (H_trans _ _ _ _ cube_symm) ht
  have hz := (cube_thermal_sign m g u T hg.le h.u0 ht).2 false
  apply Window.high hs hg ht' ha.small hw hz _ (measure_cube h ht ht')
  · apply mul_le_mul_of_nonneg_right _ (volume m).le
    unfold Window.stepSize
    linarith only [hs.off.1]
  exact (h.infrared hs ht ht' ha).trans
    (add_le_add_right (mul_le_mul_of_nonneg_right (by norm_num) (volume m).le) _)

theorem large (hg : 0 < g) (hl : g ≤ 1/2^72) (hu : 0 ≤ u) (hu' : u ≤ g/8) :
    ∀ᶠ m : ℕ in atTop, ∀ T : ℝ, 0 < T → T ≤ g^2/160 →
      let ω := gibbs (H (ordering _) (cubeJ m) g u) T false
      0.0004 ≤ ω (M cubeColor * M cubeColor) / (Fintype.card (Cube m):ℝ)^2 := by
  have hd : 0 < g/20 := by positivity
  have hv : g/20 ≤ 1/10^15 := by linarith only [hl]
  filter_upwards [CWalk.large hd hv] with m hm
  intro T ht ht'
  exact Window.normalized (grand hm (cube m hg hl hu hu') ht ht')

end Rep

end Kondo
