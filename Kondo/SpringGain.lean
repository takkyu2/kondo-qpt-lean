module

public import Kondo.RadialSpread
public import Kondo.RevIntSum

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


def gainN (n : ℕ) := cb n*(150*n*digit n-246*9^n)*978^n

set_option maxRecDepth 4000 in
theorem gained : 100*36000^65 ≤ Reverse.weighted gainN 36000 65 := by decide +kernel

def gain (N : ℕ) [NeZero N] (n : ℕ) :=
  wall n*0.978^n*(1.5*(n*mom N n)-2.46)

theorem gain_id (hi : 6 ≤ n) (hu : n < 65) (hv : 161 < N) :
    gain N n = gainN n/(36000:ℝ)^n/100 := by
  have ha : 246*9^n ≤ 150*n*digit n := by
    have hh := test_at tested (by omega : n<160) hi
    linarith only [hh]
  rw [gain,gainN,Nat.cast_mul,Nat.cast_mul,Nat.cast_sub ha,wall_formula,
    exact_moment check_160 (by omega : n ≤ 160+1) (by omega)]
  push_cast
  rw [show (36000:ℝ)^n=4^n*9^n*1000^n by simp only [← mul_pow]; norm_num,
    show (0.978:ℝ)^n=978^n/1000^n by rw [← div_pow]; norm_num]
  field_simp
  ring

theorem first_gains (hv : 161 < N) :
    1 ≤ ∑ i ∈ range 59, gain N (6+i) := by
  have hh := weighted_sum gainN (by norm_num : 0 < 36000) 65
  simp only [Nat.cast_ofNat] at hh
  have he : (∑ i ∈ range 59, gain N (6+i)) = Reverse.weighted gainN 36000 65/(36000:ℝ)^65/100 := by
    rw [hh,show 65=6+59 by decide,sum_range_add]
    have hz : (∑ i ∈ range 6, gainN i/(36000:ℝ)^i)=0 := by
      refine sum_eq_zero fun i hi => ?_
      rw [mem_range] at hi
      interval_cases i <;> norm_num [gainN,digit,pair_succ,pair_zero,Reverse.step]
    rw [hz,zero_add,Finset.sum_div]
    refine sum_congr rfl fun i hi => gain_id (by omega) ?_ hv
    rw [mem_range] at hi
    omega
  rw [he,div_div,le_div_iff₀ (by positivity),one_mul,mul_comm]
  exact_mod_cast gained

end Spring

end Kondo
