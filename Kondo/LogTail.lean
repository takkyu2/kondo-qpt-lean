module

public import Kondo.QLog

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

theorem q_split (hj : ∀ i j, J i j = J j i) (hs : 0 < s) (ht : s ≤ t) (x : V) :
    (∫ v in Set.Ioi s, qSq J x v / v) ≤
      qSq J x s * Real.log (t/s) + ∫ v in Set.Ioi t, qSq J x v / v := by
  rw [← Set.Ioc_union_Ioi_eq_Ioi ht,setIntegral_union (Set.Ioc_disjoint_Ioi le_rfl)
    measurableSet_Ioi ((qSq_div_int hj hs x).mono_set Set.Ioc_subset_Ioi_self)
    (qSq_div_int hj (hs.trans_le ht) x)]
  exact add_le_add_left (q_interval hj hs ht x) _

theorem log_tail (hj : ∀ i j, J i j = J j i) (hs : 0 < s) (hs' : s ≤ 1)
    (x : V) (hq : qSq J x s ≤ P) :
    tails s (fun v => qSq J x v / v) ≤ (P * (Real.log s⁻¹ + 7/10) + 1/2)/Real.pi := by
  have h1 := q_split hj hs hs' x
  rw [one_div] at h1
  have h2 := q_split hj hs (show s ≤ 2*s by linarith) x
  rw [mul_div_cancel_right₀ _ hs.ne'] at h2
  have hv : 0 ≤ qSq J x s := sum_nonneg fun _ _ => sq_nonneg _
  have h3 : Real.log 2 ≤ 7/10 := by linarith [Real.log_two_lt_d9]
  have h4 := mul_le_mul_of_nonneg_left h3 hv
  have h5 := mul_le_mul_of_nonneg_right hq (show 0 ≤ Real.log s⁻¹ + 7/10 by
    exact add_nonneg (Real.log_nonneg ((one_le_inv₀ hs).mpr hs')) (by norm_num))
  rw [tails,Nat.cast_ofNat]
  apply div_le_div_of_nonneg_right _ Real.pi_pos.le
  linarith only [h1,h2,h4,h5,q_high hj x]

theorem kernel_symmetric (hj : ∀ i j, J i j = J j i) (s : ℝ) (x y : V) :
    freeK J s x y = freeK J s y x := by
  have hh (v : ℝ) : freeR J v x y = freeR J v y x :=
    congrArg (fun M : Matrix V V ℂ => M y x) (free_trans hj v)
  simp only [freeK,freeTail,hh]

theorem free_incidence {η : V → ℝ} (hj : ∀ i j, J i j = J j i)
    (hp : bipartite J η) (hs : 0 < s) (x : V) :
    incidence (freeK J s) η x = kernelNorm J s x := by
  have he (x : V) : |η x| = 1 := by
    apply (sq_eq_sq₀ (abs_nonneg _) zero_le_one).mp
    rw [sq_abs,sq,hp.1,one_pow]
  rw [incidence,← Finset.sum_add_distrib,kernelNorm]
  refine sum_congr rfl fun i _ => ?_
  have hn := (cutoff_kernel hj hp hs).2.1 i x
  simp only [pairWeight,kernel_symmetric hj s x i,abs_div,abs_neg,abs_mul,he,
    abs_of_nonneg hn,Nat.cast_ofNat]
  norm_num

end DOS

end Kondo
