module

public import Kondo.RevSeriesUpper
public import Kondo.LogPoints

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Reverse

open Real Trinomial

variable {n k m i j : ℕ} {x y z : ℝ}

open DOS
variable {N : ℕ} [NeZero N]

open MeasureTheory Set
variable {s d C : ℝ}

theorem log_rate (hs : 0 < s) (ht : s ≤ 1/40000000) :
    s*(0.742+0.381*Real.log s⁻¹) ≤ 0.00000025 := by
  have hv := log_le_sub_one_of_pos (show (0:ℝ) < s⁻¹/2^26 by positivity)
  rw [log_div (by positivity) (by positivity),log_pow] at hv
  have hl := mul_le_mul_of_nonneg_left hv hs.le
  rw [mul_sub,mul_sub,← mul_div_assoc,mul_inv_cancel₀ hs.ne'] at hl
  push_cast at hl
  linarith only [hl,hs,ht,mul_le_mul_of_nonneg_left log_two_lt_d9.le hs.le]

theorem small (L : ℕ) (x : Honey L) (hd : 0 < d) (ht : d ≤ 1/80000000)
    (hv : 4000 ≤ ((L:ℝ)+3)*d) (hs : s ∈ Ioc d (2*d)) :
    qSq (honeyJ L) x s ≤ 0.00000025/d := by
  have hs' := hd.trans hs.1
  have hs1 := hs.2
  have hq := DOS.honey_q L hs' (hv.trans (by gcongr; exact hs.1.le)) (by linarith) x
  have hn : 0 ≤ qSq (honeyJ L) x s := sum_nonneg fun _ _ => sq_nonneg _
  rw [le_div_iff₀ hd,mul_comm]
  exact (mul_le_mul_of_nonneg_right hs.1.le hn).trans
    ((mul_le_mul_of_nonneg_left hq hs'.le).trans (log_rate hs' (by linarith)))

end Reverse

end Kondo
