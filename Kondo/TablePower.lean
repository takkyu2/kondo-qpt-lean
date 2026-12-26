module

public import Kondo.TableSum

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Gas

open Kondo.Flow

variable {V : Type} [Fintype V] {A B : Op V} {u : ℝ → Op V}
  {r : ℝ}

theorem pow_change (hr : 1 ≤ r) (ha : ‖A‖ ≤ r) (hb : ‖B‖ ≤ r) (n : ℕ) :
    ‖A^n - B^n‖ ≤ (n:ℝ) * ‖A-B‖ * r^n := by
  have hr₀ := zero_le_one.trans hr
  induction n with
  | zero => simp
  | succ n ih =>
    have he : A^(n+1) - B^(n+1) = (A^n - B^n)*A + B^n*(A-B) := by
      rw [pow_succ,pow_succ,sub_mul,mul_sub]
      abel
    rw [he]
    refine (norm_add_le _ _).trans (le_trans (add_le_add (norm_mul_le _ _) (norm_mul_le _ _)) ?_)
    have hp := (norm_pow_le B n).trans (pow_le_pow_left₀ (norm_nonneg _) hb n)
    refine le_trans (add_le_add
      (mul_le_mul ih ha (norm_nonneg _) (by positivity))
      (mul_le_mul_of_nonneg_right hp (norm_nonneg _))) ?_
    rw [Nat.cast_succ,pow_succ]
    linarith only [le_mul_of_one_le_right
      (show 0 ≤ r^n * ‖A-B‖ by positivity) hr]

theorem slope_nat (h : HasDerivAt u A 0) :
    Tendsto (fun n : ℕ => (n:ℝ) • (u (1/n) - u 0)) atTop (𝓝 A) := by
  have ht : Tendsto (fun n : ℕ => (1:ℝ)/n) atTop (𝓝[≠] (0:ℝ)) :=
    tendsto_nhdsWithin_iff.mpr ⟨tendsto_one_div_atTop_nhds_zero_nat,by
      filter_upwards [eventually_gt_atTop 0] with n hn
      exact (show (1:ℝ)/n ≠ 0 by positivity)⟩
  simpa [Function.comp_def] using! (hasDerivAt_iff_tendsto_slope_zero.mp h).comp ht

theorem near_one (h : HasDerivAt u A 0) (h0 : u 0 = 1) :
    ∀ᶠ n : ℕ in atTop, ‖u (1/n)‖ ≤ Real.exp ((‖A‖+1)/n) := by
  filter_upwards [(slope_nat h).norm.eventually (gt_mem_nhds
    (show ‖A‖ < ‖A‖+1 by linarith)),eventually_gt_atTop 0] with n he hn
  have hp : (0:ℝ) < n := by exact_mod_cast hn
  change ‖(n:ℝ) • (u (1/n) - u 0)‖ < ‖A‖+1 at he
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos hp,h0,mul_comm] at he
  have hx := (lt_div_iff₀ hp).mpr he
  have ht := norm_add_le (u (1/n)-1) (1:Op V)
  rw [sub_add_cancel,norm_one] at ht
  exact ht.trans ((add_le_add_left hx.le 1).trans (Real.add_one_le_exp _))

end Gas

end Kondo
