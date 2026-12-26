module

public import Kondo.Chord

@[expose] public section

noncomputable section

open Classical Matrix Finset
open MeasureTheory Filter Topology
open scoped Matrix ComplexConjugate ComplexOrder

namespace Kondo

namespace DOS

open Levels

variable {V D : Type} [Fintype V] [Fintype D] {J : V → V → ℝ} {g s r P : ℝ}

variable {N : ℕ} [NeZero N]

theorem root_pow_sum (k : ℕ) (hk : k < N) :
    ∑ j : ZMod N, root j ^ k = if k = 0 then (N:ℂ) else 0 := by
  have he : (↑k:ZMod N) = 0 ↔ k = 0 := by
    rw [ZMod.natCast_eq_zero_iff]
    exact ⟨fun h => Nat.eq_zero_of_dvd_of_lt h hk,fun h => by simp [h]⟩
  simpa only [mul_comm _ (k:ZMod N),root_multiple,he] using char_sum (k:ZMod N)

theorem root_pow_period (j : ZMod N) : root j ^ N = 1 := by
  rw [← root_multiple,ZMod.natCast_self,zero_mul,root_zero]

theorem phase_sum (N : ℕ) [NeZero N] (w : ℂ) :
    ∑ j : ZMod N, ∑ k ∈ range N, (w * root j) ^ k = (N:ℂ) := by
  simp only [mul_pow]
  rw [sum_comm,sum_eq_single 0]
  · simp [ZMod.card]
  · intro k hk hn
    rw [← Finset.mul_sum,root_pow_sum _ (mem_range.mp hk),ite_eq_right hn,mul_zero]
  simp [NeZero.pos N]

theorem inv_phase (N : ℕ) [NeZero N] (w : ℂ) (hw : ‖w‖ < 1) :
    ∑ j : ZMod N, (1-w*root j)⁻¹ = (N:ℂ) * (1-w^N)⁻¹ := by
  have hN : 1-w^N ≠ 0 := by
    intro h
    have hv := congrArg norm (sub_eq_zero.mp h)
    rw [norm_one,norm_pow] at hv
    exact (pow_lt_one₀ (norm_nonneg _) hw (NeZero.ne N)).ne' hv
  rw [← div_eq_mul_inv,eq_div_iff hN,Finset.sum_mul]
  refine Eq.trans ?_ (phase_sum N w)
  apply sum_congr rfl
  intro j _
  have hj : 1-w*root j ≠ 0 := by
    intro h
    have hv := congrArg norm (sub_eq_zero.mp h)
    rw [norm_one,norm_mul,root_norm,mul_one] at hv
    exact hw.ne' hv
  apply mul_left_cancel₀ hj
  rw [← mul_assoc,mul_inv_cancel₀ hj,one_mul,mul_neg_geom_sum,mul_pow,root_pow_period,mul_one]

def poisson (w : ℂ) := 2 * (1-w)⁻¹ - 1

theorem poisson_sum (N : ℕ) [NeZero N] (w : ℂ) (hw : ‖w‖ < 1) :
    ∑ j : ZMod N, (poisson (w*root j)).re = N * (poisson (w^N)).re := by
  rw [← Complex.re_sum]
  simp only [poisson,sum_sub_distrib,← Finset.mul_sum,inv_phase N w hw,sum_const,
    card_univ,ZMod.card,nsmul_eq_mul,mul_one]
  rw [show 2 * ((N:ℂ)*(1-w^N)⁻¹) - N = (N:ℂ)*(2*(1-w^N)⁻¹-1) by ring]
  simp

end DOS

end Kondo
