module

public import Kondo.BandInt

@[expose] public section

noncomputable section

open Classical Matrix Finset
open MeasureTheory Filter Topology
open scoped Matrix ComplexConjugate ComplexOrder

namespace Kondo

namespace DOS

open Levels

variable {V D : Type} [Fintype V] [Fintype D] {J : V → V → ℝ} {g s r P : ℝ}

open Kondo.Flow Resp

variable {U : Matrix V V ℝ} {e y : V → ℝ} {m t : ℝ}

theorem q_antitone (hj : ∀ i j, J i j = J j i) (hs : 0 < s) (ht : s ≤ t) (x : V) :
    qSq J x t ≤ qSq J x s := by
  obtain ⟨U,e,hE⟩ := modes_exist J hj
  rw [← qRow_eq hE hj (hs.trans_le ht),← qRow_eq hE hj hs]
  refine sum_le_sum fun k _ => mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
  rw [← one_div,← one_div (s^2+e k^2)]
  exact one_div_le_one_div_of_le (by positivity) (add_le_add_left (pow_le_pow_left₀ hs.le ht 2) _)

theorem q_interval (hj : ∀ i j, J i j = J j i) (hs : 0 < s) (ht : s ≤ t) (x : V) :
    (∫ v in Set.Ioc s t, qSq J x v / v) ≤ qSq J x s * Real.log (t/s) := by
  have hi : IntervalIntegrable (fun v => v⁻¹) volume s t := by
    rw [intervalIntegrable_inv_iff]
    exact Or.inr (by simp [Set.uIcc_of_le ht,hs.not_ge])
  have hh := (qSq_div_int hj hs x).mono_set (Set.Ioc_subset_Ioi_self (a := t))
  have he := hi.1
  refine (setIntegral_mono_on hh (he.const_mul (qSq J x s)) measurableSet_Ioc ?_).trans_eq ?_
  · intro v hv
    rw [div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_right (q_antitone hj hs hv.1.le x)
      (inv_nonneg.mpr (hs.trans hv.1).le)
  rw [← intervalIntegral.integral_of_le ht,intervalIntegral.integral_const_mul,
    integral_inv_of_pos hs (hs.trans_le ht)]

theorem q_high (hj : ∀ i j, J i j = J j i) (x : V) :
    (∫ v in Set.Ioi (1:ℝ), qSq J x v / v) ≤ 1/2 := by
  have hi := integrableOn_Ioi_rpow_of_lt (a := -3) (by norm_num) (zero_lt_one : (0:ℝ) < 1)
  refine (setIntegral_mono_on (qSq_div_int hj zero_lt_one x) hi measurableSet_Ioi ?_).trans_eq ?_
  · intro v hv
    have h0 := zero_lt_one.trans (show 1 < v from hv)
    apply (div_le_div_of_nonneg_right (free_col hj h0 x) h0.le).trans_eq
    rw [Real.rpow_neg h0.le,Real.rpow_ofNat]
    field_simp
  rw [integral_Ioi_rpow_of_lt (by norm_num : (-3:ℝ) < -1) zero_lt_one]
  norm_num

end DOS

end Kondo
