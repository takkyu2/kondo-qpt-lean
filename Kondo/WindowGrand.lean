module

public import Kondo.WindowHigh
public import Kondo.CWalkFilter
public import Kondo.CubeSign

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Window

open Kondo.Cubic DOS Real Routes CWalk
open scoped ComplexConjugate

variable {m n i j l N : ℕ} {x y z a b d : ℝ} {u w f : Cube m → ℝ}

variable {ω : Op (Cube m) →ₗ[ℝ] ℝ} {g T : ℝ}

theorem grand_measure (m : ℕ) (hg : 0 < g) (hl : g ≤ 1/2^62)
    (ht : 0 < T) (ht' : T ≤ g^2/160) :
    MeasureBound (Cubic.box m g T) g T (0.05328*(Fintype.card (Cube m):ℝ)*exchangeErrorScale g) := by
  have h := cube_weak m (small hg (hl.trans (by norm_num : (1:ℝ)/2^62 ≤ 1/2^22)))
  intro x f v hx hr
  exact Interpolate.minor h (ordering_injective _) cube_symm (cube_bip m) ht (range_T hg hl ht')
    (Thermo.cube m h.mid.1 (by positivity)) (cube_eigen m h.mid.1) hx hr

theorem grand (h : Size m (g/20)) (hg : 0 < g) (hl : g ≤ 1/2^62)
    (ht : 0 < T) (ht' : T ≤ g^2/160) :
    0.0004 * (Fintype.card (Cube m):ℝ) ≤ magnet (Cubic.box m g T) 0 := by
  have ht1 : T ≤ 1 := (range_T hg hl ht').trans (by linarith only [hl])
  obtain ⟨a,ha⟩ := Cubic.choose ht ht1
  have hw : State (Cubic.box m g T) :=
    FilterSpin.grand_state (H_trans _ _ _ _ cube_symm) ht
  have hs := (cube_thermal_sign m g 0 T hg.le le_rfl ht).2 false
  apply high h hg ht' ha.small hw hs _ (grand_measure m hg hl ht ht')
  · have hp := off_pos h
    have hq := step_pos
    have hb := bill h hg hl
    linarith only [mul_le_mul_of_nonneg_right hb (volume m).le,
      mul_nonneg (mul_pos hp hq).le (volume m).le]
  exact (h.infrared hg hl ht ht' ha).trans (add_le_add_right (mul_le_mul_of_nonneg_right (by norm_num) (volume m).le) _)

end Window

end Kondo
