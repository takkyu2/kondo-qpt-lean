module

public import Kondo.RadialDen
public import Kondo.RevConvolve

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


variable {h s t r : ℝ}

def weight (h : ℝ) (n : ℕ) (s : ℝ) :=
  (n+1:ℝ)*(speed h/width h s)^n / (width h s)^2

theorem weight_nn (hh : 0 ≤ h) (n : ℕ) (s : ℝ) : 0 ≤ weight h n s := by
  have hw := width_pos hh s
  unfold weight speed
  positivity

theorem power_triangle (ht : 0 ≤ t) (m : ℕ) :
    (∑ n ∈ range m, (n+1:ℝ)*t^n) ≤ (∑ n ∈ range m, t^n)^2 := by
  refine le_trans ?_ (Reverse.bounds (fun n => t^n) (fun n => pow_nonneg ht n) m).1
  apply le_of_eq
  refine sum_congr rfl fun i _ => ?_
  have hp : conv (fun n => t^n) i = ∑ _ ∈ range (i+1), t^i := by
    refine sum_congr rfl fun j hj => ?_
    rw [← pow_add,Nat.add_sub_of_le (Nat.le_of_lt_succ (mem_range.mp hj))]
  rw [hp,sum_const,card_range,nsmul_eq_mul,Nat.cast_add,Nat.cast_one]

theorem geometric (ht : 0 ≤ t) (hp : t < 1) (m : ℕ) :
    (∑ n ∈ range m, (n+1:ℝ)*t^n) * (1-t)^2 ≤ 1 := by
  have hb := mul_le_mul_of_nonneg_right (power_triangle ht m) (sq_nonneg (1-t))
  rw [← mul_pow,geom_sum_mul_neg] at hb
  exact hb.trans (by nlinarith [pow_nonneg ht m,pow_le_one₀ ht hp.le (n := m)])

theorem polynomial (hh : 0 ≤ h) (hr : 0 ≤ r)
    (ht : speed h*r < width h s) (m : ℕ) :
    (∑ n ∈ range m, weight h n s * r^n)*(width h s - speed h*r)^2 ≤ 1 := by
  have hw := width_pos hh s
  have hc : 0 < speed h := by unfold speed; positivity
  have he := geometric (t := speed h*r/width h s) (by positivity)
    ((div_lt_one hw).mpr ht) m
  rw [Finset.sum_mul] at he ⊢
  refine le_trans (le_of_eq ?_) he
  refine sum_congr rfl fun i _ => ?_
  rw [weight,show speed h*r/width h s=speed h/width h s*r by ring,mul_pow _ r]
  field_simp

end Radial

end Kondo
