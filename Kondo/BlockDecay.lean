module

public import Kondo.Profiles
public import Kondo.Transfer

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology

namespace Kondo

open Plane

theorem honey_block_decay (g u : ℝ) (hg : 9 ≤ g) (hu : 0 ≤ u)
    (W : Bool × ℤ × ℤ → Bool × ℤ × ℤ → ℝ)
    (hW : SpinLimit Honey honeyMod (fun L => H (ordering _) (honeyJ L) g u) W) :
    (∀ R : ℕ, 0 < R → 0 ≤ smear R (honeyCell W) 0 ∧
      smear R (honeyCell W) 0 ≤ (g/(8*(g-177/20)))/(R:ℝ)^2) ∧
    Tendsto (fun R => smear R (honeyCell W) 0) atTop (𝓝 0) := by
  have hp := ((honey_bulk g u (by linarith) hu).2 W hW).2.2
  have hd : 0 < g-177/20 := by linarith
  have he (R : ℕ) (hr : 0 < R) :
      0 ≤ smear R (honeyCell W) 0 ∧
        smear R (honeyCell W) 0 ≤ (g/(8*(g-177/20)))/(R:ℝ)^2 := by
    refine ⟨variance_nonneg hW.form hp R,?_⟩
    have hh := profile_limit honey_separates (fun n => honey_local n g u hg hu)
      hW (points_inj R) (weights R)
    rw [weight_norm] at hh
    have hv := cov_cell hp R 0 0
    rw [sub_zero] at hv
    rw [← hv]
    apply div_le_div_of_nonneg_right _ (sq_nonneg _)
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    linarith
  refine ⟨he,?_⟩
  have ht : Tendsto (fun R : ℕ => (R:ℝ)^2) atTop atTop :=
    (tendsto_pow_atTop (by decide : 2 ≠ 0)).comp tendsto_natCast_atTop_atTop
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (tendsto_const_nhds.div_atTop ht)
    ((eventually_gt_atTop 0).mono fun n hn => (he n hn).1)
    ((eventually_gt_atTop 0).mono fun n hn => (he n hn).2)

end Kondo
