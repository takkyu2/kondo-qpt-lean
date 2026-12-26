module

public import Kondo.TrailData
public import Kondo.TrailWeight

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Growth

open Kondo.Flow Pulse

variable {V : Type} [Fintype V] {o : V → ℕ} {J K : V → V → ℝ}
  {i j : V} {g u a : ℝ} {n : ℕ} {S R : Finset V} {X : Op V}

def boost (J : V → V → ℝ) (a : ℝ) (i : V) (d : Run V) :=
  2^depth d * amount J a i d

theorem boost_nn (ha : 0 ≤ a) (J : V → V → ℝ) (i : V) (d : Run V) :
    0 ≤ boost J a i d := mul_nonneg (by positivity) (amount_nn _ ha _ _)

theorem mild_series (m : Mild o J g u a) (i : V) {z : ℝ} (hz : 0 ≤ z) (hz' : z < 30) :
    (∑ d, z^depth d * amount J a i d) ≤ (1-z/30)⁻¹ := by
  rw [Fintype.sum_option,Fintype.sum_sigma]
  refine le_trans (add_le_add ?_ ?_)
    (geo_end (by positivity : 0 ≤ z/30) (by linarith) (level V))
  · simp only [depth,amount,← mul_pow,← div_eq_mul_one_div,le_refl]
  refine sum_le_sum fun k _ => ?_
  simp only [depth,amount]
  rw [← Finset.mul_sum]
  refine (mul_le_mul_of_nonneg_left
    (sum_order m.sym m.row m.pos.le m.small i k.val) (pow_nonneg hz _)).trans_eq ?_
  rw [← mul_pow,← div_eq_mul_one_div]

theorem boost_total (m : Mild o J g u a) (i : V) : ∑ d, boost J a i d ≤ 15/14 := by
  exact (mild_series m i (by norm_num : (0:ℝ) ≤ 2) (by norm_num)).trans (by norm_num)

theorem boost_size (m : Mild o J g u a) (i : V) :
    ∑ d, boost J a i d * (extent i d).card ≤ 15/11 := by
  refine le_trans ?_ ((mild_series m i (by norm_num : (0:ℝ) ≤ 8) (by norm_num)).trans
    (by norm_num))
  refine sum_le_sum fun d _ => ?_
  have hh : ((extent i d).card : ℝ) ≤ 4^depth d := by
    exact_mod_cast (extent_size i d).trans (power_size _)
  refine (mul_le_mul_of_nonneg_left hh (boost_nn m.pos.le _ _ _)).trans_eq ?_
  rw [boost,mul_right_comm,← mul_pow]
  norm_num

end Growth

end Kondo
