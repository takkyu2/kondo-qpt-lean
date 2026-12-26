module

public import Kondo.CutGrad

@[expose] public section

noncomputable section

open Classical Matrix Finset
open MeasureTheory Filter
open scoped Matrix ComplexConjugate ComplexOrder

namespace Kondo

namespace Mirror

variable {V : Type} [Fintype V] {J K L : V → V → ℝ} {s d t : ℝ}
  {η f : V → ℝ} {A B : Matrix V V ℂ}

def distK (J K : V → V → ℝ) := ∑ i, ∑ j, |J i j - K i j|

theorem tails_cost (hj : ∀ i j, J i j = J j i) (hd : 0 < d) :
    (∑ i, ∑ j, freeTail J d i j) ≤ Fintype.card V / d := by
  rw [sum_comm]
  apply le_trans (sum_le_sum (s := univ) fun j _ => integral_col hj hd j)
  simp [div_eq_mul_inv]

theorem shift_tail (hj : ∀ i j, J i j = J j i) (hk : ∀ i j, K i j = K j i)
    (hd : 0 < d) (ht : 0 < t) :
    distK (freeTail J d) (freeTail K d) ≤
      2*t*Fintype.card V/d + t⁻¹*diffSq J K / (3*d^3) := by
  let x (i j : V) (s : ℝ) := ‖freeR J s i j‖^2
  let y (i j : V) (s : ℝ) := ‖freeR K s i j‖^2
  let u (i j : V) (s : ℝ) := |x i j s - y i j s| - t*(x i j s + y i j s)
  have hx (i j : V) : IntegrableOn (x i j) (Set.Ioi d) := tail_integrable hj hd i j
  have hy (i j : V) : IntegrableOn (y i j) (Set.Ioi d) := tail_integrable hk hd i j
  have hi (i j : V) : IntegrableOn (u i j) (Set.Ioi d) :=
    ((hx i j).sub (hy i j)).abs.sub (((hx i j).add (hy i j)).const_mul t)
  have he (s : ℝ) (hs : d < s) : (∑ i, ∑ j, u i j s) ≤ t⁻¹*diffSq J K * (s^4)⁻¹ := by
    rw [mul_assoc]
    apply le_trans _ (mul_le_mul_of_nonneg_left (matrix_change hj hk (hd.trans hs))
      (by positivity : 0 ≤ t⁻¹))
    simp only [frob,Matrix.sub_apply,Finset.mul_sum]
    exact sum_le_sum fun i _ => sum_le_sum fun j _ => scalar_move ht _ _
  have ha (i j : V) :
      |freeTail J d i j - freeTail K d i j| - t*(freeTail J d i j + freeTail K d i j) ≤
        ∫ s in Set.Ioi d, u i j s := by
    unfold u
    have hr : IntegrableOn (fun s => |x i j s - y i j s|) (Set.Ioi d) :=
      ((hx i j).sub (hy i j)).abs
    have hr' : IntegrableOn (fun s => x i j s + y i j s) (Set.Ioi d) := (hx i j).add (hy i j)
    rw [integral_sub hr (hr'.const_mul t),integral_const_mul,integral_add (hx i j) (hy i j)]
    change |(∫ s in Set.Ioi d, x i j s) - ∫ s in Set.Ioi d, y i j s| - _ ≤ _
    refine sub_le_sub ?_ le_rfl
    rw [← integral_sub (hx i j) (hy i j)]
    exact abs_integral_le_integral_abs
  have hh := (sum_le_sum (s := univ) fun i _ => sum_le_sum (s := univ) fun j _ => ha i j).trans
    (integral_bound hd hi he)
  simp only [sum_sub_distrib,← Finset.mul_sum,sum_add_distrib] at hh
  unfold distK
  have hp := mul_le_mul_of_nonneg_left (add_le_add (tails_cost hj hd) (tails_cost hk hd)) ht.le
  simp only [div_eq_mul_inv] at hp hh ⊢
  linarith

end Mirror

end Kondo
