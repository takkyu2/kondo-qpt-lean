module

public import Kondo.FlowEq

@[expose] public section

noncomputable section

open Classical Matrix Finset
open MeasureTheory Filter Topology
open scoped Matrix ComplexConjugate ComplexOrder

namespace Kondo

open Resp

namespace Flow

variable {I V : Type} [Fintype I] [Fintype V]

theorem flow {ν : I → ℝ} {e : V → ℝ} {C W : Matrix I V ℝ} {T b m : ℝ}
    (he : ∀ i j, W i j = (ν i - e j) * C i j)
    (hc : ∀ y, size (C *ᵥ y) ≤ size y)
    (hw : ∀ y, size (W *ᵥ y) ≤ m * size y)
    (ht : 0 ≤ T) (hb : 0 ≤ b) (hbt : 2*b*T ≤ 1) (y : V → ℝ) :
    size (gate T ν (C *ᵥ y)) ≤
      size (damp e y b) + m * ∫ v in (0:ℝ)..b, size (damp e y v) := by
  have hy (v : ℝ) (hv : v ∈ Set.Icc 0 b) :
      size (wave T ν e W y v) ≤ m * size (damp e y v) := by
    have hh : 2*v*T ≤ 1 := (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hv.2 zero_le_two) ht).trans hbt
    exact (wave_le ht hv.1 hh _ _ _ _).trans (hw _)
  have h := estimate hb (wave_d he T y) (wave_cont T ν e W y)
    (show Continuous (fun v => m * size (damp e y v)) from
      continuous_const.mul (damp_cont e y)) hy
  rw [wave_zero,intervalIntegral.integral_const_mul] at h
  exact h.trans (add_le_add ((wave_le ht hb hbt _ _ _ _).trans (hc _)) le_rfl)

end Flow

end Kondo
