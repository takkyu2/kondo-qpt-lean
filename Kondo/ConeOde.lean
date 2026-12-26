module

public import Kondo.ConeDist

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology Set Metric NormedSpace
open scoped Matrix Kronecker

namespace Kondo

namespace Pulse

variable {E : Type} [NormedRing E] [NormedAlgebra ℝ E] [CompleteSpace E]

theorem evolution [ProperSpace E] {C : Set E} {A f : ℝ → E} {b : ℝ}
    (hb : 0 ≤ b) (hc : IsClosed C) (hi : f 0 ∈ C)
    (ha : ContinuousOn A (Set.Icc 0 b))
    (hf : ∀ t ∈ Set.Icc 0 b, HasDerivAt f (A t * f t) t)
    (hm : ∀ t ∈ Set.Icc 0 b, ∀ s : ℝ, 0 ≤ s → ∀ y ∈ C, exp (s • A t)*y ∈ C) :
    f b ∈ C := by
  have hn : C.Nonempty := ⟨_,hi⟩
  have h1 : ContinuousOn f (Set.Icc 0 b) :=
    fun t ht => (hf t ht).continuousAt.continuousWithinAt
  have h2 := (continuous_infDist_pt C).comp_continuousOn h1
  obtain ⟨K,hK⟩ := isCompact_Icc.exists_bound_of_continuousOn ha
  have h0 : infDist (f 0) C ≤ 0 := (infDist_zero_of_mem hi).le
  have h3 : infDist (f b) C ≤ gronwallBound 0 K 0 (b-0) := by
    refine le_gronwallBound_of_liminf_deriv_right_le
      (f := fun t => infDist (f t) C) (f' := fun t => ‖A t‖*infDist (f t) C)
      h2 ?_ h0 ?_ b ⟨hb,le_rfl⟩
    · intro t ht r hr
      obtain ⟨y,hy,he⟩ := hc.exists_infDist_eq_dist hn (f t)
      have ht' := Set.Ico_subset_Icc_self ht
      exact slope (hf t ht') (fun s hs => hm t ht' s hs y hy) he hr
    · intro t ht
      rw [add_zero]
      exact mul_le_mul_of_nonneg_right (hK t (Set.Ico_subset_Icc_self ht)) infDist_nonneg
  rw [gronwallBound_ε0,zero_mul] at h3
  exact (hc.mem_iff_infDist_zero hn).mpr (le_antisymm h3 infDist_nonneg)

end Pulse

end Kondo
