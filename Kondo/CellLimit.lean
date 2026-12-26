module

public import Kondo.Cell

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology

namespace Kondo

namespace Plane

variable {W : Site → Site → ℝ}

theorem variance_nonneg (hw : SpinForm W) (ht : Periodic W) (R : ℕ) :
    0 ≤ smear R (honeyCell W) 0 := by
  have hh := cov_cell ht R 0 0
  rw [sub_zero] at hh
  rw [← hh]
  exact div_nonneg (div_nonneg (hw.2.2.2 _ _ _) (sq_nonneg _)) (sq_nonneg _)

theorem variance_max (hw : SpinForm W) (ht : Periodic W) (R : ℕ) (x : Pt) :
    smear R (honeyCell W) x ≤ smear R (honeyCell W) 0 := by
  have hh := cov_cs hw (weights R) (points R x) (points R 0)
  have hl := div_le_div_of_nonneg_right
    (div_le_div_of_nonneg_right hh (sq_nonneg (R:ℝ))) (sq_nonneg (R:ℝ))
  rw [add_div,add_div, mul_div_assoc,mul_div_assoc,cov_cell ht,cov_cell ht,cov_cell ht,
    sub_zero,sub_self,sub_zero] at hl
  linarith

theorem variance_limit (hw : SpinForm W) (ht : Periodic W) :
    ∃ b, 0 ≤ b ∧ b ≤ 1/4 ∧ (∀ m : ℕ, 0 < m → b ≤ smear m (honeyCell W) 0) ∧
      Tendsto (fun n : ℕ => smear n (honeyCell W) 0) atTop (𝓝 b) := by
  obtain ⟨b,hb,hl,hu⟩ := mean_limit (cell_bound hw)
    (fun m _ => variance_nonneg hw ht m) (fun m _ => variance_max hw ht m)
  refine ⟨b,hb,(hl 1 (by decide)).trans ?_,hl,hu⟩
  exact (le_abs_self _).trans (smooth_bound (by decide : 0 < 1) (cell_bound hw) _)

end Plane

theorem honey_variance (g u : ℝ) (hg : 0 < g) (hu : 0 ≤ u)
    (W : Bool × ℤ × ℤ → Bool × ℤ × ℤ → ℝ)
    (hW : SpinLimit Honey honeyMod (fun L => H (ordering _) (honeyJ L) g u) W) :
    ∃ b, 0 ≤ b ∧ b ≤ 1/4 ∧ (∀ m : ℕ, 0 < m → b ≤ smear m (honeyCell W) 0) ∧
      Tendsto (fun n : ℕ => smear n (honeyCell W) 0) atTop (𝓝 b) := by
  exact Plane.variance_limit hW.form (((honey_bulk g u hg hu).2 W hW).2.2)

end Kondo
