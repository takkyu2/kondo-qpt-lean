module

public import Kondo.RevSquare
public import Kondo.RevConvolve

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Radial

open Real DOS Reverse
open scoped ComplexConjugate

variable {N n m p q : ℕ} [NeZero N] {a b c d u v x y z : ℂ}

theorem beta_step (n : ℕ) : ((n:ℝ)+1)*wall (n+1) = ((n:ℝ)+1/2)*wall n := by
  rw [wall_succ]
  field_simp

theorem beta_half (n : ℕ) :
    (n+1:ℝ)*conv wall (n+1) = 2*∑ i ∈ range (n+1), (i+1:ℝ)*wall (i+1)*wall (n-i) := by
  let h := fun i : ℕ => (i:ℝ)*wall i*wall (n+1-i)
  have hh (i : ℕ) (hi : i ∈ range (n+1+1)) :
      (n+1:ℝ)*(wall i*wall (n+1-i)) = h i+h (n+1-i) := by
    simp only [h]
    rw [mem_range] at hi
    rw [Nat.sub_sub_self (by omega),Nat.cast_sub (by omega),Nat.cast_add,Nat.cast_one]
    ring
  have he : (∑ i ∈ range (n+1+1), h (n+1-i)) = ∑ i ∈ range (n+1+1), h i := by
    simpa only [Nat.add_sub_cancel] using sum_range_reflect h (n+1+1)
  rw [conv,Finset.mul_sum,sum_congr rfl hh,sum_add_distrib,he,← _root_.two_mul,sum_range_succ']
  simp only [h,Nat.cast_add,Nat.cast_one,Nat.cast_zero,zero_mul,add_zero,Nat.add_sub_add_right]

theorem beta_conv (n : ℕ) : conv wall n = 1 := by
  induction n with
  | zero => simp [conv,wall_zero]
  | succ n ih =>
    have hx (i : ℕ) (hi : i ∈ range (n+1)) :
        2*((i+1:ℝ)*wall (i+1)*wall (n-i)) =
        (n+1:ℝ)*(wall i*wall (n-i)) +
          ((i:ℝ)*wall i*wall (n-i) - ((n-i:ℕ):ℝ)*wall (n-i)*wall i) := by
      rw [mem_range] at hi
      rw [beta_step,Nat.cast_sub (by omega)]
      ring
    have he : (∑ i ∈ range (n+1), ((n-i:ℕ):ℝ)*wall (n-i)*wall i) =
        ∑ i ∈ range (n+1), (i:ℝ)*wall i*wall (n-i) := by
      have hy := sum_range_reflect (fun i => (i:ℝ)*wall i*wall (n-i)) (n+1)
      simp only [Nat.add_sub_cancel] at hy
      refine Eq.trans ?_ hy
      refine sum_congr rfl fun i hi => ?_
      rw [Nat.sub_sub_self (Nat.le_of_lt_succ (mem_range.mp hi))]
    have ht := beta_half n
    rw [Finset.mul_sum,sum_congr rfl hx,sum_add_distrib,sum_sub_distrib,he,sub_self,add_zero,
      ← Finset.mul_sum] at ht
    exact (mul_left_cancel₀ (by positivity : (n+1:ℝ) ≠ 0)) (ht.trans (congrArg (fun r : ℝ => (n+1:ℝ)*r) ih))

end Radial

end Kondo
