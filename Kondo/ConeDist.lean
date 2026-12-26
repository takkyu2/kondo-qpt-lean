module

public import Kondo.ChoiTwin

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology Set Metric NormedSpace
open scoped Matrix Kronecker

namespace Kondo

namespace Pulse

variable {E : Type} [NormedRing E] [NormedAlgebra ℝ E] [CompleteSpace E]

theorem start (A y : E) (t : ℝ) :
    HasDerivAt (fun s : ℝ => exp ((s-t) • A) * y) (A*y) t := by
  let u : ℝ → ℝ := fun s => s-t
  have hu : HasDerivAt u 1 t := (hasDerivAt_id' t).sub_const t
  have ha := (hasDerivAt_exp_smul_const' A (u t)).scomp t hu
  simpa only [Function.comp_def,u,sub_self,zero_smul,exp_zero,mul_one,one_smul] using!
    ha.mul_const y

theorem slope {C : Set E} {A y : E} {t : ℝ} {f : ℝ → E}
    (hf : HasDerivAt f (A*f t) t) (hm : ∀ s : ℝ, 0 ≤ s → exp (s • A)*y ∈ C)
    (hy : infDist (f t) C = dist (f t) y) {r : ℝ} (hr : ‖A‖ * infDist (f t) C < r) :
    ∃ᶠ z in 𝓝[>] t, (z-t)⁻¹*(infDist (f z) C-infDist (f t) C) < r := by
  have hd : ‖A*f t-A*y‖ < r := by
    rw [← mul_sub]
    rw [hy,dist_eq_norm] at hr
    exact lt_of_le_of_lt (norm_mul_le _ _) hr
  have ha := (hf.sub (start A y t)).hasDerivWithinAt (s := Set.Ici t)
  apply ((ha.liminf_right_slope_norm_le hd).and_eventually self_mem_nhdsWithin).mono
  intro z hz
  obtain ⟨ha',ht⟩ := hz
  have ht' : 0 < z-t := sub_pos.mpr ht
  have hb := infDist_le_dist_of_mem (x := f z) (hm (z-t) ht'.le)
  simp only [Pi.sub_apply,sub_self,zero_smul,exp_zero,one_mul] at ha'
  rw [dist_eq_norm] at hb
  rw [hy,dist_eq_norm]
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left (sub_le_sub hb le_rfl) (by positivity)) ha'

end Pulse

end Kondo
