module

public import Kondo.EigenMin

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Polymer

open Kondo.Flow

variable {V : Type} [Fintype V] {M P D Y : Op V} {a b t : ℝ}

theorem min_osc (M P : Op V) :
    minEnergy M - minEnergy P ≤ ∑ x, ∑ y, |(M-P) x y| := by
  obtain ⟨ω,hω,he⟩ := minEnergy_exists P
  refine le_trans (sub_le_sub (minEnergy_le M hω) he.ge) ?_
  rw [← map_sub,← density_coords ω]
  change (∑ x, ∑ y, (M-P) x y * coords ω x y) ≤ _
  exact sum_le_sum fun x _ => sum_le_sum fun y _ => (le_abs_self _).trans (by
    rw [abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) (hω.coords_bound x y))

theorem min_cont : Continuous (minEnergy (V := V)) := by
  rw [continuous_iff_continuousAt]
  intro P
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  refine squeeze_zero (fun _ => norm_nonneg _) (g := fun M => ∑ x, ∑ y, |(M-P) x y|)
    (fun M => ?_) ?_
  · rw [Real.norm_eq_abs,abs_le]
    refine ⟨?_,min_osc _ _⟩
    have h := min_osc P M
    simp only [Matrix.sub_apply,abs_sub_comm (P _ _) (M _ _)] at h
    rw [neg_le,neg_sub]
    exact h
  · have hc : Continuous (fun M => ∑ x, ∑ y, |(M-P) x y|) := by fun_prop
    simpa using hc.tendsto P

def Regular (M : Op V) := ∀ v : Config V → ℝ, v ≠ 0 → 0 < size (M *ᵥ v)

theorem size_strict {v : Config V → ℝ} (hv : v ≠ 0) : 0 < size v := by
  have hh := self_pos hv
  rw [dot_sq] at hh
  exact lt_of_le_of_ne (nonneg _) (by intro h; rw [← h] at hh; norm_num at hh)

theorem min_path {F : ℝ → Op V} (ht : 0 ≤ t) (hc : Continuous F)
    (h0 : 0 < minEnergy (F 0)) (hs : ∀ s ∈ Set.Icc 0 t, (F s)ᵀ = F s)
    (hr : ∀ s ∈ Set.Icc 0 t, Regular (F s)) : 0 < minEnergy (F t) := by
  by_contra! hx
  obtain ⟨s,he,hs0⟩ := intermediate_value_Icc' ht (min_cont.comp hc).continuousOn
    (show (0:ℝ) ∈ Set.Icc (minEnergy (F t)) (minEnergy (F 0)) from ⟨hx,h0.le⟩)
  change minEnergy (F s) = 0 at hs0
  obtain ⟨v,hv,hm⟩ := min_vector (hs s he)
  have h := hr s he v hv
  simp [hm,hs0,size] at h

end Polymer

end Kondo
