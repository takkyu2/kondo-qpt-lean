module

public import Kondo.GullUnits
public import Kondo.GullPolys

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Gull

open Real

variable {h l n m k i j z : ℕ} {a b c d p r t w x y u v : ℝ}

theorem wave_bound (ht : wave i ≤ t) : wave (weights i)/100 ≤ tail t := by
  have h1 := boost_bound ht 10
  have h2 : wave (boost (boost i 5) 25) ≤ t^125 := boost2 ht 5 25
  have h3 : wave (boost (boost i 16) 32) ≤ t^512 := boost2 ht 16 32
  have h4 : wave (boost (boost (boost i 15) 9) 10) ≤ t^1350 := boost3 ht 15 9 10
  have h5 : wave (boost (boost (boost i 18) 16) 16) ≤ t^4608 := boost3 ht 18 16 16
  have h6 : wave (boost (boost (boost i 18) 32) 32) ≤ t^18432 := boost3 ht 18 32 32
  unfold wave at *
  unfold weights tail
  push_cast
  simp only [add_div,mul_div_assoc]
  linarith only [h1,h2,h3,h4,h5,h6]

theorem first_val (p : ℕ) : coin (major p) = main (frac p) := by
  unfold coin major main frac V Q
  push_cast
  have := s_pos
  field_simp
  ring

theorem other_val (p z : ℕ) :
    coin (minor p z) = link (frac p) + wave (weights (Q-z^2))/100 := by
  unfold coin minor link frac wave V
  rw [Nat.cast_add,Nat.cast_mul,Nat.cast_add,Nat.cast_mul,Nat.cast_mul,
    Nat.cast_mul,Nat.cast_mul,show (Q:ℝ)=(S:ℝ)^2 by simp [Q]]
  push_cast
  have := s_pos
  field_simp
  ring

theorem budget_val (i j : ℕ) :
    (budget i j:ℝ)/(V:ℝ)^2 = bound (coin i) (coin j) := by
  have hv := v_pos
  unfold budget bound coin
  rcases le_total i j with h|h
  · rw [Nat.sub_eq_zero_of_le h,max_eq_left (sub_nonpos.mpr
      (div_le_div_of_nonneg_right (by exact_mod_cast h) hv.le))]
    push_cast
    ring
  rw [max_eq_right (sub_nonneg.mpr (div_le_div_of_nonneg_right (by exact_mod_cast h) hv.le))]
  push_cast [Nat.cast_sub h]
  ring

end Gull

end Kondo
