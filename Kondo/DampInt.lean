module

public import Kondo.DampWeight

@[expose] public section

noncomputable section

open Classical Matrix Finset
open MeasureTheory Filter Topology
open scoped Matrix ComplexConjugate ComplexOrder

namespace Kondo

namespace DOS

open Levels

variable {V D : Type} [Fintype V] [Fintype D] {J : V → V → ℝ} {g s r P : ℝ}

open Kondo.Flow Resp

variable {U : Matrix V V ℝ} {e y : V → ℝ} {m t : ℝ}

open Real

variable {a b d : ℝ} {x : V}

variable {η : V → ℝ}

theorem damp_time (hs : 0 < s) (hb : 0 ≤ b) (hbs : b*s ≤ 1/2) (e y : V → ℝ) :
    (∫ v in (0:ℝ)..b, v * size (damp e (hi 0 e y) v)^2) ≤ 3/8 * qPos s e y := by
  have hint (i : V) (_ : i ∈ univ) : IntervalIntegrable
      (fun v => v*(damp e (hi 0 e y) v i)^2) volume 0 b := by
    apply Continuous.intervalIntegrable
    unfold damp
    fun_prop
  simp only [size_sq,Finset.mul_sum,intervalIntegral.integral_finsetSum hint,qPos]
  refine sum_le_sum fun i _ => ?_
  simp only [damp,hi,posWeight]
  split
  · rename_i h
    simp only [mul_pow,← mul_assoc,intervalIntegral.integral_mul_const]
    exact mul_le_mul_of_nonneg_right (timeSq_cost hs h.le hb hbs) (sq_nonneg _)
  simp

theorem damp_time_slice (hs : 0 < s) (hb : 1 ≤ b) (hbs : b*s ≤ 1/2) (e y : V → ℝ) :
    (∫ v in (1:ℝ)..b, v * size (damp e (hi 0 e y) v)^2) ≤ 3/8 * qPos s e y := by
  have h0 := zero_le_one.trans hb
  refine le_trans (intervalIntegral.integral_mono_interval zero_le_one hb le_rfl ?_ ?_)
    (damp_time hs h0 hbs e y)
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    exact mul_nonneg ht.1.le (sq_nonneg _)
  exact (continuous_id'.mul ((damp_cont e (hi 0 e y)).pow 2)).intervalIntegrable 0 b

theorem young_time (ha : 0 < a) (ht : 0 < t) (r : ℝ) :
    r ≤ a*t⁻¹ + (4*a)⁻¹*(t*r^2) := by
  field_simp
  linarith only [sq_nonneg (t*r-2*a)]

theorem int_young (ha : 0 < a) (hb : 1 ≤ b) (f : ℝ → ℝ) (hf : Continuous f) :
    (∫ t in (1:ℝ)..b, f t) ≤ a*log b + (4*a)⁻¹ * ∫ t in (1:ℝ)..b, t*f t^2 := by
  have hi : IntervalIntegrable (fun t : ℝ => t⁻¹) volume 1 b := by
    rw [intervalIntegrable_inv_iff]
    exact Or.inr (by simp [Set.uIcc_of_le hb])
  have hj := (continuous_id'.mul (hf.pow 2)).intervalIntegrable (μ := volume) 1 b
  refine (intervalIntegral.integral_mono_on hb (hf.intervalIntegrable _ _)
    ((hi.const_mul a).add (hj.const_mul (4*a)⁻¹))
    (fun t ht => young_time ha (zero_lt_one.trans_le ht.1) (f t))).trans_eq ?_
  rw [intervalIntegral.integral_add (hi.const_mul _) (hj.const_mul _),
    intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul,
    integral_inv_of_pos zero_lt_one (by linarith),div_one]
  rfl

end DOS

end Kondo
