module

public import Kondo.TablePower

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

theorem product_limit (h : HasDerivAt u A 0) (h0 : u 0 = 1) :
    Tendsto (fun n : ℕ => u (1/n)^n) atTop (𝓝 (exp A)) := by
  let v := fun t : ℝ => exp (t • A)
  have hv : HasDerivAt v A 0 := by
    simpa [v] using! hasDerivAt_exp_smul_const A (0:ℝ)
  have he : v 0 = 1 := by simp [v]
  have hδ : Tendsto (fun n : ℕ => (n:ℝ)*‖u (1/n)-v (1/n)‖) atTop (𝓝 0) := by
    have hx := (slope_nat (h.sub hv)).norm
    simpa only [Pi.sub_apply,h0,he,sub_self,sub_zero,norm_zero,norm_smul,Real.norm_of_nonneg,
      Nat.cast_nonneg] using hx
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  have hb := hδ.mul_const (Real.exp (‖A‖+1))
  rw [zero_mul] at hb
  apply squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) _ hb
  filter_upwards [near_one h h0,near_one hv he,eventually_gt_atTop 0] with n hu hn hp
  have hnp : (n:ℝ) ≠ 0 := by positivity
  have hpow : v (1/n)^n = exp A := by
    rw [show v (1/n) = exp (((1:ℝ)/n) • A) from rfl,← Matrix.exp_nsmul,
      ← Nat.cast_smul_eq_nsmul ℝ,smul_smul,mul_one_div,div_self hnp,one_smul]
  have hr : 1 ≤ Real.exp ((‖A‖+1)/n) := Real.one_le_exp (by positivity)
  have hh := pow_change hr hu hn n
  rw [← Real.exp_nat_mul,mul_div_cancel₀ _ hnp] at hh
  rw [← hpow]
  exact hh

end Gas

end Kondo
