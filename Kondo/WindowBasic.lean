module

public import Kondo.GridBoundFinal
public import Kondo.RouteFraction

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

theorem mono (h : ∀ k, u k ≤ w k) : τ u ≤ τ w :=
  div_le_div_of_nonneg_right (sum_le_sum fun k _ => h k) (volume m).le

theorem const (x : ℝ) : τ (fun _ : Cube m => x) = x := by
  simp only [τ,sum_const,card_univ,nsmul_eq_mul]
  field_simp [(volume m).ne']

theorem add (u w : Cube m → ℝ) : τ (fun k => u k+w k) = τ u + τ w := by
  rw [τ,sum_add_distrib,add_div]
  rfl

theorem sub (u w : Cube m → ℝ) : τ (fun k => u k-w k) = τ u - τ w := by
  rw [τ,sum_sub_distrib,sub_div]
  rfl

theorem mul (x : ℝ) (w : Cube m → ℝ) : τ (fun k => x*w k) = x*τ w := by
  rw [τ,← Finset.mul_sum,mul_div_assoc]
  rfl

theorem sum_hat (w f : Cube m → ℝ) :
    τ (fun k => hat w k*f k) = ∑ i, w i * coeff f i := by
  simp only [τ,hat,coeff,Finset.sum_mul,mul_assoc,← mul_div_assoc,Finset.mul_sum,← sum_div]
  rw [sum_comm]
  simp only [mul_comm (co _ _) (f _)]

theorem hat_mean (hu : Sym u) : τ (hat u) = u 0 := by
  simpa [co] using hu.reflect 0

theorem power0 (x : Cube m) :
    coeff (fun _ : Cube m => 1) x = if x=0 then 1 else 0 := by
  simp only [coeff,τ,one_mul,co_sum]
  split <;> simp only [div_self (volume m).ne', zero_div]

theorem zero_freq (m : ℕ) :
    τ (fun k : Cube m => if k=0 then 1 else 0) = 1/(Fintype.card (Cube m):ℝ) := by
  simp [τ]

end Window

end Kondo
