module

public import Kondo.CWalkDCert
public import Kondo.CWalkValue
public import Kondo.CWalkConv

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace CWalk

open DOS Kondo.Cubic Real Reverse
open scoped ComplexConjugate

variable {m n l i j r N : ℕ} {s d g : ℝ}

theorem conv_formula (a : ℕ → ℕ) (b : ℕ → ℝ) (S : ℝ)
    (h : ∀ i ≤ n, b i = a i / S^i) :
    conv b n = pairSum a n / S^n := by
  rw [conv,pairSum,addUp_sum,Nat.cast_sum,Finset.sum_div]
  refine sum_congr rfl fun i hi => ?_
  have hh := Nat.le_of_lt_succ (mem_range.mp hi)
  rw [h _ hh,h _ (Nat.sub_le _ _),div_mul_div_comm,Nat.cast_mul,← pow_add,Nat.add_sub_of_le hh]

theorem diag_code (l : ℕ) :
    diagValue l = Reverse.weighted dcode 576 l / (576:ℝ)^l := by
  have ht := Reverse.weighted_sum dcode (by norm_num : 0 < 576) l
  simp only [Nat.cast_ofNat] at ht
  rw [diagValue,ht]
  refine sum_congr rfl fun j _ => ?_
  rw [conv_formula closed μ 36 (fun i _ => μ_code i),wall_formula,dcode,Nat.cast_mul,
    cat_cast,pow_mul,show (576:ℝ)^j=36^j*(4^2)^j by rw [← mul_pow]; norm_num]
  push_cast
  field_simp

theorem diag_bounds : 1.058427 ≤ diagValue 48 ∧ diagValue 48 ≤ 1.058428 := by
  have h : (1058427:ℝ) * 576^48 ≤ Reverse.weighted dcode 576 48 * (1000000:ℝ) ∧
      Reverse.weighted dcode 576 48 * (1000000:ℝ) ≤ 1058428 * 576^48 := by exact_mod_cast dcert
  rw [diag_code,le_div_iff₀ (by positivity),div_le_iff₀ (by positivity)]
  generalize Reverse.weighted dcode 576 48 = a at *
  generalize (576:ℝ)^48 = v at *
  constructor <;> linarith

end CWalk

end Kondo
