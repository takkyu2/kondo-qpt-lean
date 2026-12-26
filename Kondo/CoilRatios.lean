module

public import Kondo.CoilDigits

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Coil

open Real DOS Reverse Bloch Radial
open scoped ComplexConjugate

variable {N n m p q L : ℕ} [NeZero N] {h s d : ℝ} {u a : ℂ}


theorem ratio (hn : 160 ≤ n) (hv : n+1 < N) :
    (n-3:ℝ)*Reverse.delta N n ≤ mom N (n+1) ∧
    mom N (n+1) ≤ (n-2:ℝ)*Reverse.delta N n := by
  have hs : sandwich N 160 := by
    have hh : (157:ℝ)*9*digit 160 ≤ 158*digit 161 ∧
        159*(digit 161:ℝ) ≤ 158*9*digit 160 := by exact_mod_cast Reverse.start.2.2
    rw [sandwich,exact_moment check_160 (by decide : 160 ≤ 160+1) (by omega),
      exact_moment check_160 (by decide : 161 ≤ 160+1) (by omega)]
    generalize digit 160 = a at *
    generalize digit 161 = b at *
    norm_num
    constructor <;> linarith only [hh.1,hh.2]
  obtain ⟨ha,hb⟩ := propagate (by decide : 100 ≤ 160) hn hv hs
  unfold Reverse.delta
  constructor <;> linarith only [ha,hb]

theorem next_delta (hn : 160 ≤ n) (hv : n+2 < N) :
    0.98*Reverse.delta N n ≤ Reverse.delta N (n+1) ∧
      Reverse.delta N (n+1) ≤ Reverse.delta N n := by
  constructor
  · obtain ⟨_,ha⟩ := ratio (by omega : 160 ≤ n+1) hv
    have hb := (ratio hn (by omega : n+1<N)).1
    push_cast at ha
    have hc : (160:ℝ) ≤ n := by exact_mod_cast hn
    have he : mom N (n+1)=mom N (n+2)+Reverse.delta N (n+1) := by unfold Reverse.delta; ring
    apply le_of_mul_le_mul_left _ (show (0:ℝ)<n by linarith)
    linarith only [ha,hb,he,mul_le_mul_of_nonneg_right hc (delta_nn N n),delta_nn N n]
  rw [Reverse.delta,Reverse.delta,← sub_nonneg, mom,mom,mom]
  rw [DOS.avg,DOS.avg,DOS.avg,← sub_div,← sub_div,← sub_div,← sum_sub_distrib,← sum_sub_distrib,← sum_sub_distrib]
  apply div_nonneg _ (by positivity)
  apply sum_nonneg
  intro k _
  rw [pow_succ _ (n+1),pow_succ _ n]
  linarith only [mul_nonneg (pow_nonneg (rev_bounds k).1 n) (sq_nonneg (1-rev k))]

end Coil

end Kondo
