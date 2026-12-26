module

public import Kondo.LogInt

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

open Real

variable {a b d : ℝ} {x : V}

def LogControl (J : V → V → ℝ) (s a b : ℝ) :=
  ∀ x, ∀ v ∈ Set.Icc s 1, qSq J x v ≤ ceilingQ a b v

theorem q_one (hj : ∀ i j, J i j = J j i) (x : V) :
    (∫ v in Set.Ioi (1:ℝ), qSq J x v) ≤ 1 := by
  simpa only [freeTail,qSq,one_div,inv_one,← integral_finsetSum _
    (fun y _ => tail_integrable hj zero_lt_one y x)] using integral_col hj zero_lt_one x

theorem q_low (hj : ∀ i j, J i j = J j i) (hs : 0 < s) (hs' : s ≤ 1)
    (h : LogControl J s a b) (x : V) :
    (∫ v in Set.Ioi s, qSq J x v) ≤ a+b-s*(ceilingQ a b s+b)+1 := by
  have hi : IntegrableOn (ceilingQ a b) (Set.Ioc s 1) :=
    (show ContinuousOn (ceilingQ a b) (Set.Icc s 1) from
      fun _ hv => (ceil_cont a b (hs.trans_le hv.1)).continuousWithinAt).integrableOn_Icc.mono_set
      Set.Ioc_subset_Icc_self
  have hh := (qSq_int hj hs x).mono_set (Set.Ioc_subset_Ioi_self (a := (1:ℝ)))
  rw [← Set.Ioc_union_Ioi_eq_Ioi hs',setIntegral_union (Set.Ioc_disjoint_Ioi le_rfl)
    measurableSet_Ioi hh (qSq_int hj zero_lt_one x),← ceil_int_plain a b hs hs']
  exact add_le_add (setIntegral_mono_on hh hi measurableSet_Ioc
    (fun v hv => h x v (Set.Ioc_subset_Icc_self hv))) (q_one hj x)

theorem q_div_low (hj : ∀ i j, J i j = J j i) (hs : 0 < s) (hs' : s ≤ 1)
    (h : LogControl J s a b) (x : V) :
    (∫ v in Set.Ioi s, qSq J x v / v) ≤ a*log s⁻¹ + b/2*(log s⁻¹)^2 + 1/2 := by
  have hi : IntegrableOn (fun v => ceilingQ a b v / v) (Set.Ioc s 1) :=
    (show ContinuousOn (fun v => ceilingQ a b v / v) (Set.Icc s 1) from
      fun _ hv => ((ceil_cont a b (hs.trans_le hv.1)).div continuousAt_id
        (hs.trans_le hv.1).ne').continuousWithinAt).integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
  have hh := (qSq_div_int hj hs x).mono_set (Set.Ioc_subset_Ioi_self (a := (1:ℝ)))
  rw [← Set.Ioc_union_Ioi_eq_Ioi hs',setIntegral_union (Set.Ioc_disjoint_Ioi le_rfl)
    measurableSet_Ioi hh (qSq_div_int hj zero_lt_one x),← ceil_int_div a b hs hs']
  refine add_le_add (setIntegral_mono_on hh hi measurableSet_Ioc ?_) (q_high hj x)
  intro v hv
  exact div_le_div_of_nonneg_right (h x v (Set.Ioc_subset_Icc_self hv)) (hs.trans hv.1).le

end DOS

end Kondo
