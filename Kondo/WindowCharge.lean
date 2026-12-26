module

public import Kondo.WindowTail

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

open Grid

theorem surcharge_fee (h : Size m d) {k : Cube m} (hk : k ≠ 0) {u : ℝ} (hu : 0 ≤ u)
    (hc : u ≤ 0.36) (hb : u*(1-p d k) ≤ 3/10^12) :
    charge (p d k)*(1+u)^2 ≤ surcharge d k := by
  have hn := charge_nonneg (p_one h k)
  have hx := sub_pos.mpr (p_lt h hk)
  have hy : 0 < 1-γ k := by
    rw [γ,sub_sub_cancel]
    exact div_pos (Q_pos hk) (by norm_num)
  have hv : 0.864*charge (p d k) ≤ 0.4*(1-γ k)⁻¹ := by
    apply (mul_le_mul_of_nonneg_left (charge_cap (p_one h k))
      (show (0:ℝ) ≤ 0.864 by norm_num)).trans
    have hg : 0.8068*(1-γ k) ≤ 1-p d k := by rw [γ]; linarith only [gap h k]
    field_simp
    linarith only [hg,hy]
  have ht : 0 ≤ γ k^(2*retries) := by rw [pow_mul]; positivity
  unfold surcharge
  linarith only [mul_le_mul_of_nonneg_left (scale_error h k hu hc hb) hn,
    mul_le_mul_of_nonneg_left hv ht]

end Window

end Kondo
