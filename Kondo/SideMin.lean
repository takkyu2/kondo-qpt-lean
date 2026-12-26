module

public import Kondo.AuxLine

@[expose] public section

noncomputable section

open Classical Matrix Finset
open MeasureTheory Filter Topology
open scoped Matrix ComplexConjugate ComplexOrder

namespace Kondo

open Set

namespace Path

variable {a b x v : ℝ} {f : ℝ → ℝ}

theorem min_right (ha : a ≤ x) (hb : x < b) (hm : IsMinOn f (Icc a b) x)
    (hd : HasDerivAt f v x) : 0 ≤ v := by
  apply ge_of_tendsto hd.tendsto_slope_zero_right
  filter_upwards [self_mem_nhdsWithin, (eventually_lt_nhds (sub_pos.mpr hb)).filter_mono
    nhdsWithin_le_nhds] with t ht ht'
  change 0 < t at ht
  have h : f x ≤ f (x+t) := hm (show x+t ∈ Icc a b from ⟨by linarith,by linarith⟩)
  rw [smul_eq_mul]
  exact mul_nonneg (inv_nonneg.mpr ht.le) (sub_nonneg.mpr h)

theorem min_left (ha : a < x) (hb : x ≤ b) (hm : IsMinOn f (Icc a b) x)
    (hd : HasDerivAt f v x) : v ≤ 0 := by
  apply le_of_tendsto hd.tendsto_slope_zero_left
  filter_upwards [self_mem_nhdsWithin, (eventually_gt_nhds (sub_neg.mpr ha)).filter_mono
    nhdsWithin_le_nhds] with t ht ht'
  change t < 0 at ht
  have h : f x ≤ f (x+t) := hm (show x+t ∈ Icc a b from ⟨by linarith,by linarith⟩)
  rw [smul_eq_mul]
  exact mul_nonpos_of_nonpos_of_nonneg (inv_nonpos.mpr ht.le) (sub_nonneg.mpr h)

end Path

end Kondo
