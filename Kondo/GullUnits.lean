module

public import Kondo.GullInteger

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Gull

open Real

variable {h l n m k i j z : ℕ} {a b c d p r t w x y u v : ℝ}

def frac (i : ℕ) := i/(S:ℝ)
def wave (i : ℕ) := i/(Q:ℝ)
def coin (i : ℕ) := i/(V:ℝ)

theorem s_pos : 0 < (S:ℝ) := by norm_num [S]
theorem q_pos : 0 < (Q:ℝ) := by norm_num [Q,S]
theorem v_pos : 0 < (V:ℝ) := by norm_num [V,S]
theorem wave_nn (i : ℕ) : 0 ≤ wave i := div_nonneg (by positivity) q_pos.le
theorem coin_nn (i : ℕ) : 0 ≤ coin i := div_nonneg (by positivity) v_pos.le
theorem frac_nn (i : ℕ) : 0 ≤ frac i := div_nonneg (by positivity) s_pos.le

theorem boost_bound (ht : wave i ≤ t) (n : ℕ) : wave (boost i n) ≤ t^n := by
  have hh : boost i n * Q^n ≤ i^n * Q := Nat.div_mul_le_self _ _
  refine le_trans ?_ (pow_le_pow_left₀ (wave_nn i) ht n)
  unfold wave
  have hv := q_pos
  rw [div_pow,div_le_div_iff₀ hv (by positivity)]
  exact_mod_cast hh

theorem boost2 (ht : wave i ≤ t) (m n : ℕ) :
    wave (boost (boost i m) n) ≤ t^(m*n) := by
  rw [pow_mul]
  exact boost_bound (boost_bound ht m) n

theorem boost3 (ht : wave i ≤ t) (l m n : ℕ) :
    wave (boost (boost (boost i l) m) n) ≤ t^(l*m*n) := by
  rw [pow_mul]
  exact boost_bound (boost2 ht l m) n

end Gull

end Kondo
