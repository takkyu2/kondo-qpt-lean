module

public import Kondo.GridFirst

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Grid

open Kondo.Cubic DOS Real
open scoped ComplexConjugate

variable {m n i j l N : ℕ} {x y z a b d : ℝ}

theorem near_region (k : Cube m) (hk : 0.97 ≤ γ k) :
    2.35*(1-γ k) ≤ 1-profile k := by
  nlinarith only [dispersion k,mul_le_mul_of_nonneg_right hk
    (sub_nonneg.mpr (le_of_abs_le (gamma_abs k))),le_of_abs_le (gamma_abs k)]

theorem away (k : Cube m) (hk : γ k ≤ 0.97) : profile k ≤ 0.93 := by
  by_cases h : γ k ≤ 0.9
  · linarith only [h,nearest k]
  nlinarith only [dispersion k,mul_nonneg (sub_nonneg.mpr (le_of_not_ge h))
    (sub_nonneg.mpr hk)]

theorem profile_lt {k : Cube m} (hk : k ≠ 0) : profile k < 1 := by
  have hv := nearest k
  rw [γ] at hv
  linarith only [hv,Q_pos hk]

end Grid

end Kondo
