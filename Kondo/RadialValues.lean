module

public import Kondo.RadialFloor
public import Kondo.RadialLoss

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Radial

open Real DOS Reverse Bloch
open scoped ComplexConjugate

variable {N n m p q : ℕ} [NeZero N] {a b c d u v x y z : ℂ}


variable {h : ℝ}

def spreadFee (N : ℕ) [NeZero N] (m : ℕ) (h : ℝ) :=
  ∑ n ∈ range m, coeff h n * ((3/2)*mom N (n+1))

def meanFee (N : ℕ) [NeZero N] (m : ℕ) (h : ℝ) :=
  ∑ n ∈ range m, coeff h n * (3*Reverse.delta N n)

theorem coeff_pos (h : ℝ) (n : ℕ) : 0 < coeff h n :=
  mul_pos (mul_pos (by positivity) (wall_pos _)) (pow_pos (rate_pos _) _)

theorem sum_part (N m : ℕ) [NeZero N] (x y u v : ℂ) (h : ℝ) :
    (∑ n ∈ range m, coeff h n * part N n x y u v) =
     spreadFee N m h * var x y u v + meanFee N m h * av x y u v := by
  simp only [spreadFee,meanFee,Finset.sum_mul,part,mul_add,sum_add_distrib,mul_assoc]

theorem rate_99 (hh : 0 ≤ h) (hl : h ≤ 0.3) : 0.99 ≤ rate h := by
  rw [rate,le_div_iff₀ (by positivity)]
  nlinarith

theorem mean_five (hw : 161 < N) :
    1.44 ≤ ∑ n ∈ range 5, (n+1:ℝ) * wall (n+1) * 0.99^n * (3*Reverse.delta N n) := by
  have hx (n : ℕ) (hn : n ∈ range 5) :
      (n+1:ℝ) * wall (n+1) * 0.99^n * (3*Reverse.delta N n) =
      (n+1:ℝ) * wall (n+1) * 0.99^n * (3*(edgeDigit n/((9:ℝ)^n*9))) := by
    rw [mem_range] at hn
    rw [edge_formula (by omega) (by omega)]
  rw [sum_congr rfl hx]
  norm_num [sum_range_succ,wall_succ,wall_zero,edgeDigit,digit,pair_succ,pair_zero,Reverse.step]

theorem mean_bound (hw : 161 < N) (hm : 5 ≤ m) (hh : 0 ≤ h) (hl : h ≤ 0.3) :
    1.44 ≤ meanFee N m h := by
  refine (mean_five hw).trans (le_trans ?_ (sum_le_sum_of_subset_of_nonneg
    (range_mono hm) (f := fun n => coeff h n * (3*Reverse.delta N n))
    (fun i _ _ => mul_nonneg (coeff_pos _ _).le (mul_nonneg (by norm_num) (delta_nn _ _)))))
  refine sum_le_sum fun n _ => ?_
  have hd := delta_nn N n
  have hb := wall_pos (n+1)
  rw [coeff]
  gcongr
  exact rate_99 hh hl

end Radial

end Kondo
