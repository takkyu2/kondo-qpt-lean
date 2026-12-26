module

public import Kondo.LogCost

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

variable {ℓ v : ℝ} {K : V → V → ℝ}

structure Small (g ℓ : ℝ) : Prop where
  pos : 0 < g
  tiny : g ≤ 1/2^22
  scale : ℓ = log (20/g)
  low : 18 ≤ ℓ
  cost : g*ℓ^2 ≤ 0.00008

theorem upper_log :
    18 ≤ log (20/(1/2^22)) ∧ log (20/(1/2^22)) ≤ 18.28 := by
  rw [show (20:ℝ)/(1/2^22) = 5/4 * 2^26 by norm_num,log_mul (by norm_num) (by norm_num),
    Real.log_pow,Nat.cast_ofNat]
  constructor
  · linarith [log_two_gt_d9,log_nonneg (by norm_num : (1:ℝ) ≤ 5/4)]
  linarith [log_two_lt_d9,log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 5/4)]

theorem scaled_square {G : ℝ} (hg : 0 < g) (hG : g ≤ G) (h : 2 ≤ log (20/G)) :
    g*(log (20/g))^2 ≤ G*(log (20/G))^2 := by
  have hp := hg.trans_le hG
  have hs := sqrt_pos.mpr hg
  have ht := sqrt_pos.mpr hp
  have h1 := log_le_sub_one_of_pos (div_pos ht hs)
  rw [Real.log_div ht.ne' hs.ne',Real.log_sqrt hp.le,Real.log_sqrt hg.le] at h1
  have h2 : √g * log (20/g) ≤ √G * log (20/G) := by
    rw [Real.log_div (by norm_num) hg.ne',Real.log_div (by norm_num) hp.ne']
    have he := mul_le_mul_of_nonneg_left h1 hs.le
    rw [mul_sub _ _ 1,mul_div_cancel₀ _ hs.ne'] at he
    have hm := mul_le_mul_of_nonneg_left h (sub_nonneg.mpr (sqrt_le_sqrt hG))
    rw [Real.log_div (by norm_num) hp.ne'] at hm
    linarith only [he,hm]
  have h3 : 0 ≤ log (20/g) := le_trans (by linarith : 0 ≤ log (20/G))
    (log_le_log (by positivity) (div_le_div_of_nonneg_left (by norm_num) hg hG))
  have hh := pow_le_pow_left₀ (by positivity) h2 2
  rwa [mul_pow,mul_pow,sq_sqrt hg.le,sq_sqrt hp.le] at hh

theorem small (hg : 0 < g) (hG : g ≤ 1/2^22) : Small g (log (20/g)) := by
  refine ⟨hg,hG,rfl,upper_log.1.trans (log_le_log (by norm_num)
    (div_le_div_of_nonneg_left (by norm_num) hg hG)),?_⟩
  have ht := upper_log
  refine (scaled_square hg hG (by linarith)).trans ?_
  exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith) ht.2 2)
    (by norm_num : (0:ℝ) ≤ 1/2^22)).trans (by norm_num)

theorem Small.linear (h : Small g ℓ) : g*ℓ ≤ 0.000005 := by
  have hl := h.low
  have hp := h.pos
  linarith only [h.cost,mul_le_mul_of_nonneg_left hl (show 0 ≤ g*ℓ from
    mul_nonneg hp.le (by linarith))]

end DOS

end Kondo
