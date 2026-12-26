module

public import Kondo.RowPole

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

theorem qRow_neg (e y : V → ℝ) (s : ℝ) :
    qRow s (-e) y = qRow s e y := by simp [qRow]

theorem low_projection (hs : 0 < s) (hp : 0 ≤ P) (hq : qRow s e y ≤ P^2) :
    size (band e y - hi 0 e y) ≤ s*P := by
  apply le_of_sq_le_sq _ (by positivity)
  rw [size_sq,mul_pow]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hq (sq_nonneg _))
  rw [qRow,Finset.mul_sum]
  apply sum_le_sum
  intro j _
  rcases lt_trichotomy (e j) 0 with h|h|h
  · simp only [Pi.sub_apply,hi,band,fermi,↓reduceIte,neg_lt_zero,neg_eq_zero,
      not_lt_of_ge h.le,h.ne]
    simpa using (show 0 ≤ s^2*((s^2+e j^2)⁻¹*y j^2) by positivity)
  · simp only [Pi.sub_apply,hi,band,fermi,h,neg_zero,lt_self_iff_false,↓reduceIte,
      sub_zero,zero_pow (by decide : (2:ℕ) ≠ 0),add_zero,Nat.cast_ofNat]
    rw [← mul_assoc,mul_inv_cancel₀ (by positivity),one_mul]
    nlinarith [sq_nonneg (y j)]
  simp only [Pi.sub_apply,hi,band,fermi,↓reduceIte,neg_lt_zero,h,one_mul,sub_self]
  simpa using (show 0 ≤ s^2*((s^2+e j^2)⁻¹*y j^2) by positivity)

theorem exp_pole {x : ℝ} (hs : 0 < s) (ht : 0 ≤ t) (hx : 0 < x) (hb : t*s ≤ 1) :
    (t * Real.exp (-(t*x)))^2 ≤ (s^2+x^2)⁻¹ := by
  rw [Real.exp_neg,← div_eq_mul_inv,div_pow,← one_div (s^2+x^2),
    div_le_div_iff₀ (by positivity) (by positivity),one_mul]
  have hh := pow_le_pow_left₀ (by positivity) hb 2
  have he := pow_le_pow_left₀ (by positivity) (Real.add_one_le_exp (t*x)) 2
  nlinarith [mul_nonneg ht hx.le]

theorem damp_pole (hs : 0 < s) (hp : 0 ≤ P) (hq : qRow s e y ≤ P^2)
    (ht : 0 ≤ t) (hb : t*s ≤ 1) :
    t * size (damp e (hi 0 e y) t) ≤ P := by
  apply le_of_sq_le_sq _ hp
  rw [mul_pow,size_sq,Finset.mul_sum]
  refine le_trans ?_ hq
  refine sum_le_sum fun k _ => ?_
  rw [damp,hi]
  split
  · rename_i h
    rw [mul_pow,← mul_assoc,← mul_pow]
    exact mul_le_mul_of_nonneg_right (exp_pole hs ht h hb) (sq_nonneg _)
  simp only [mul_zero,zero_pow (by decide : (2:ℕ) ≠ 0)]
  positivity

end DOS

end Kondo
