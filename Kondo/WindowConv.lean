module

public import Kondo.WindowBasic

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

def power (d : ℝ) (n : ℕ) (x : Cube m) := coeff (fun k => p d k ^ n) x

theorem prod_nonneg (hu : ∀ i, 0 ≤ u i) (hw : ∀ i, 0 ≤ coeff w i) (x : Cube m) :
    0 ≤ coeff (fun k => hat u k*w k) x := by
  simp only [coeff,mul_assoc,sum_hat]
  refine sum_nonneg fun i _ => mul_nonneg (hu i) ?_
  have hc (k : Cube m) : co k x * co k i = (co k (x-i) + co k (x+i))/2 := by
    simp only [co,sub_eq_add_neg,char_add,char_neg,Complex.mul_re,Complex.conj_re,Complex.conj_im]
    ring
  simp only [hc,← mul_div_assoc,mul_add,τ,sum_add_distrib,← sum_div]
  rw [div_right_comm,add_div]
  exact div_nonneg (add_nonneg (hw _) (hw _)) (by norm_num)

theorem power_nonneg (h : Size m d) (n : ℕ) (x : Cube m) : 0 ≤ power d n x := by
  induction n generalizing x with
  | zero =>
    simp only [power,pow_zero,power0]
    split <;> norm_num
  | succ n ih =>
    simp only [power,pow_succ',p]
    exact prod_nonneg (P_ok h).2.1 ih x

def M (m : ℕ) (d : ℝ) (n : ℕ) := τ (fun k : Cube m => p d k ^ n)

theorem M_nonneg (h : Size m d) (n : ℕ) : 0 ≤ M m d n := by
  simpa only [power,coeff_zero,M] using power_nonneg h n 0

theorem M_conv (m n : ℕ) (d : ℝ) :
    M m d (n+1) = ∑ i : Cube m, Routes.P m d i * power d n i := by
  simp only [M,pow_succ',p,sum_hat,power]

theorem power_one (h : Size m d) (x : Cube m) : power d 1 x = Routes.P m d x := by
  simp only [power,pow_one,p,coeff,(P_ok h).1.reflect]

theorem M_zero (h : Size m d) : τ (@p m d) = 0 :=
  (hat_mean (P_ok h).1).trans (P_zero m d)

end Window

end Kondo
