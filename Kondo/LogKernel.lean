module

public import Kondo.LogMajor
public import Kondo.CubeQ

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

theorem kernel_le (hj : ∀ i j, J i j = J j i) (hs : 0 < s) (hs' : s ≤ 1)
    (hb : 0 ≤ b) (h : LogControl J s a b) (x : V) :
    kernelNorm J s x ≤ (a+b+1)/(2*π) := by
  have h2s : s ≤ 2*s := by linarith
  have hl := (qSq_int hj hs x).mono_set (Set.Ioc_subset_Ioi_self (a := 2*s))
  have hh : (∫ v in Set.Ioc s (2*s), qSq J x v) ≤ s * qSq J x s := by
    refine (setIntegral_mono_on hl (integrableOn_const measure_Ioc_lt_top.ne)
      measurableSet_Ioc (fun v hv => q_antitone hj hs hv.1.le x)).trans_eq ?_
    rw [← intervalIntegral.integral_of_le h2s,intervalIntegral.integral_const,smul_eq_mul]
    ring
  have he := setIntegral_union (Set.Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi hl
    (qSq_int hj (hs.trans_le h2s) x)
  rw [Set.Ioc_union_Ioi_eq_Ioi h2s] at he
  have ht := tails_qSq hj hs x
  rw [tails,Nat.cast_ofNat,div_eq_iff pi_pos.ne'] at ht
  rw [le_div_iff₀ (by positivity)]
  linarith only [ht,he,hh,q_low hj hs hs' h x,mul_nonneg hs.le hb,
    mul_le_mul_of_nonneg_left (h x s ⟨le_rfl,hs'⟩) hs.le]

def logR (a b s : ℝ) :=
  (a*log s⁻¹ + b/2*(log s⁻¹)^2 + 0.7*ceilingQ a b s + 1/2)/π

theorem logR_le (hj : ∀ i j, J i j = J j i) (hs : 0 < s) (hs' : s ≤ 1)
    (h : LogControl J s a b) (x : V) :
    tails s (fun v => qSq J x v / v) ≤ logR a b s := by
  have h2 := q_split hj hs (show s ≤ 2*s by linarith) x
  rw [mul_div_cancel_right₀ _ hs.ne'] at h2
  have hv : 0 ≤ qSq J x s := sum_nonneg fun _ _ => sq_nonneg _
  have h3 : log 2 ≤ 0.7 := by linarith [log_two_lt_d9]
  have h4 := mul_le_mul_of_nonneg_left h3 hv
  rw [tails,Nat.cast_ofNat,logR]
  apply div_le_div_of_nonneg_right _ pi_pos.le
  linarith only [h2,h4,h x s ⟨le_rfl,hs'⟩,q_div_low hj hs hs' h x]

theorem honey_log (L : ℕ) (hs : 0 < s) (hv : 4000 ≤ ((L:ℝ)+3)*s) :
    LogControl (honeyJ L) s 0.742 0.381 := fun x _ hv' =>
  honey_q L (hs.trans_le hv'.1)
    (hv.trans (mul_le_mul_of_nonneg_left hv'.1 (by positivity))) hv'.2 x

theorem cube_log (M : ℕ) (hs : 0 < s) : LogControl (cubeJ M) s (4/3) 0 := by
  intro x v hv
  simpa only [ceilingQ,zero_mul,add_zero] using cube_q x (hs.trans_le hv.1)

end DOS

end Kondo
