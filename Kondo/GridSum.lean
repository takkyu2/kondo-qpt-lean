module

public import Kondo.GridOrbit
public import Kondo.GridTotal
public import Kondo.GridValue

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Grid

open Kondo.Cubic DOS Real
open scoped ComplexConjugate

variable {m n i j l N : ℕ} {x y z a b d : ℝ}

theorem tri_cast (f : ℕ → ℕ) (b : ℝ) (i : ℕ) :
    tri (fun j k l => (weighted f j k l:ℝ)/b) i = (row i f : ℝ)/b := by
  simp only [row,Reverse.addUp_sum,Nat.cast_add,Nat.cast_mul,Nat.cast_sum,Nat.cast_ofNat,tri,
    add_div,Finset.sum_div,mul_div_assoc]

theorem sum_bound (F : ℝ → ℝ) (f : ℕ → ℕ) (b : ℝ)
    (hf : ∀ i j l, F (profile (point i j l)) ≤ f (code i j l)/(b:ℝ)) :
    ∑ k : Freq 16, F (profile k) ≤ (total9 f : ℝ)/b := by
  have hw (i j l : ℕ) :
      symm16 F i j l ≤ (weighted f i j l:ℝ)/b := by
    simp only [weighted,symm16,Nat.cast_mul,mul_div_assoc]
    simpa only [mul_assoc] using
      mul_le_mul_of_nonneg_left (hf i j l)
        (show 0 ≤ (copies i : ℝ) * copies j * copies l by positivity)
  rw [fold_all,total9,Reverse.addUp_sum,Nat.cast_sum,Finset.sum_div]
  exact sum_le_sum fun i _ => (tri_mono hw i).trans_eq (tri_cast f b i)

theorem power_bound (n : ℕ) :
    avg (fun k : Freq 16 => profile k^n) ≤
      (total9 (cost n) : ℝ)/(unit:ℝ)^n/4096 - 1 + n*(3/10^7:ℝ) := by
  have h := sum_bound (fun x => x^n + 1 - n*(3/10^7:ℝ)) (cost n) ((unit:ℝ)^n)
    (fun i j l => by linarith only [cost_bound i j l n])
  rw [sum_sub_distrib,sum_add_distrib,sum_const,sum_const,card_univ,size,nsmul_eq_mul,
    nsmul_eq_mul] at h
  rw [avg,size]
  push_cast at h ⊢
  linarith only [h]

end Grid

end Kondo
