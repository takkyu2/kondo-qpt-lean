module

public import Kondo.SpringSteps

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Spring

open Real DOS Reverse Bloch Radial
open scoped ComplexConjugate

variable {N n m p q : ℕ} [NeZero N] {a b c d u v x y z : ℂ}


variable {h : ℝ}

theorem steps (hv : m < N) (hm : 64 ≤ m) (hw : 161<N) (ha : 0.978 ≤ Radial.rate h) :
    -0.33 ≤ ∑ i ∈ range m, diff N h i := by
  have h0 (i : ℕ) (hi : i ∈ range 59) : gain N (6+i) ≤ diff N h (5+i) := by
    rw [mem_range] at hi
    rw [show 6+i=5+i+1 by omega]
    exact later (by omega) hw (by omega) ha
  have ht := sum_le_sum h0
  have he : -0.33 ≤ ∑ i ∈ range 64, diff N h i := by
    rw [show 64=5+59 by decide,sum_range_add]
    linarith only [first_gains hw,ht,loss5 hw h]
  apply he.trans
  refine sum_le_sum_of_subset_of_nonneg (range_mono hm) ?_
  intro i hi hi'
  rw [mem_range] at hi hi'
  exact sub_nonneg.mpr (spread_step (by omega) hw (by omega) _)

theorem rate_min (hh : 0 ≤ h) (ht : h ≤ 0.44) : 0.978 ≤ Radial.rate h := by
  rw [Radial.rate,le_div_iff₀ (by positivity)]
  nlinarith

theorem fees (hv : m < N) (hm : 400000000000 ≤ m) (hh : 1/20000 ≤ h) (ht : h ≤ 0.44) :
    7.33-2.79*h ≤ h * spreadFee N m h := by
  have hp : 0 ≤ h := by linarith
  have hs := steps hv (by omega) (by omega) (rate_min hp ht)
  simp only [diff,sum_sub_distrib,← Finset.mul_sum] at hs
  have hu := sum_beta hh (by omega : 400000000000 ≤ m+1)
  rw [sum_range_succ',wall_zero,pow_zero] at hu
  unfold spreadFee
  linarith only [hu,mul_le_mul_of_nonneg_left hs hp]

theorem mean_five (hw : 161 < N) :
    1.41 ≤ ∑ n ∈ range 5, (n+1:ℝ) * wall (n+1) * 0.978^n * (3*Reverse.delta N n) := by
  have hx (n : ℕ) (hn : n ∈ range 5) :
      (n+1:ℝ) * wall (n+1) * 0.978^n * (3*Reverse.delta N n) =
      (n+1:ℝ) * wall (n+1) * 0.978^n * (3*(edgeDigit n/((9:ℝ)^n*9))) := by
    rw [mem_range] at hn
    rw [edge_formula (by omega) (by omega)]
  rw [sum_congr rfl hx]
  norm_num [sum_range_succ,wall_succ,wall_zero,edgeDigit,digit,pair_succ,pair_zero,Reverse.step]

theorem mean_bound (hw : 161 < N) (hm : 5 ≤ m) (hh : 0 ≤ h) (hl : h ≤ 0.44) :
    1.41 ≤ meanFee N m h := by
  refine (mean_five hw).trans (le_trans ?_ (sum_le_sum_of_subset_of_nonneg
    (range_mono hm) (f := fun n => coeff h n * (3*Reverse.delta N n))
    (fun i _ _ => mul_nonneg (coeff_pos _ _).le (mul_nonneg (by norm_num) (delta_nn _ _)))))
  refine sum_le_sum fun n _ => ?_
  have hd := delta_nn N n
  have hb := wall_pos (n+1)
  rw [coeff]
  gcongr
  exact rate_min hh hl


end Spring

end Kondo
