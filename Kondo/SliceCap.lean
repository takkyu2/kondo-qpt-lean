module

public import Kondo.BitNorm

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Pulse

open Kondo.Flow

variable {I : Type} [Fintype I]
  {F G : ℝ → Matrix I I ℝ} {b c : ℝ → ℝ} {a k : ℝ}

def pairing (x y : I → ℝ) : Matrix I I ℝ →L[ℝ] ℝ :=
  let f : Matrix I I ℝ →ₗ[ℝ] ℝ := {
    toFun := fun X => x ⬝ᵥ X *ᵥ y
    map_add' := fun _ _ => by rw [add_mulVec,dotProduct_add]
    map_smul' := fun t A => by rw [smul_mulVec,dotProduct_smul];rfl }
  ⟨f,f.continuous_of_finiteDimensional⟩

theorem strip_major (hD : ∀ s, HasDerivAt F (G s) s) (h0 : F 1 = 0)
    (hb : ∀ s, HasDerivAt b (-(c s)) s) (hb0 : b 1 = 0)
    (h : ∀ s ∈ Set.Icc (0:ℝ) 1, Cap (G s) (c s))
    (ha : a ∈ Set.Icc (0:ℝ) 1) (hna : 0 ≤ b a) : Cap (F a) (b a) := by
  refine ⟨hna,fun y => ?_⟩
  let x := F a *ᵥ y
  change size x ≤ _
  by_cases hz : size x = 0
  · rw [hz]
    exact mul_nonneg hna (nonneg _)
  let f := fun s => pairing x y (F s) - size x * (b s * size y)
  have hd (s : ℝ) : HasDerivAt f
      (pairing x y (G s) - size x * (-c s * size y)) s :=
    ((pairing x y).hasFDerivAt.comp_hasDerivAt s (hD s)).sub
      (((hb s).mul_const _).const_mul _)
  have hm : MonotoneOn f (Set.Icc (0:ℝ) 1) := by
    apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc _ _)
      (fun s _ => (hd s).continuousAt.continuousWithinAt)
      (fun s _ => (hd s).hasDerivWithinAt)
    intro s hs
    have he := (dot_le x (G s *ᵥ y)).trans
      (mul_le_mul_of_nonneg_left ((h s (interior_subset hs)).2 y) (nonneg _))
    change 0 ≤ x ⬝ᵥ G s *ᵥ y - _
    rw [neg_mul,mul_neg,sub_neg_eq_add]
    exact neg_le_iff_add_nonneg.mp (abs_le.mp he).1
  have hh := hm ha (Set.right_mem_Icc.mpr zero_le_one) ha.2
  simp only [f,h0,hb0,map_zero,mul_zero,zero_mul,sub_zero,sub_nonpos] at hh
  change x ⬝ᵥ x ≤ _ at hh
  rw [dot_sq,sq] at hh
  exact le_of_mul_le_mul_left hh ((nonneg _).lt_of_ne (Ne.symm hz))

theorem strip_linear (hD : ∀ s, HasDerivAt F (G s) s) (h0 : F 1 = 0)
    (h : ∀ s ∈ Set.Icc (0:ℝ) 1, Cap (G s) k)
    (ha : a ∈ Set.Icc (0:ℝ) 1) : Cap (F a) ((1-a)*k) := by
  apply strip_major (b := fun s => (1-s)*k) (c := fun _ => k) hD h0 _ (by simp) h ha
  · exact mul_nonneg (sub_nonneg.mpr ha.2) (h a ha).1
  intro s
  simpa using ((hasDerivAt_id' s).const_sub 1).mul_const k

theorem strip_square (hD : ∀ s, HasDerivAt F (G s) s) (h0 : F 1 = 0)
    (hk : 0 ≤ k) (h : ∀ s ∈ Set.Icc (0:ℝ) 1, Cap (G s) ((1-s)*k)) :
    Cap (F 0) (k/2) := by
  have hd (s : ℝ) : HasDerivAt (fun r : ℝ => (1-r)^2*(k/2)) (-((1-s)*k)) s := by
    convert (((hasDerivAt_id' s).const_sub 1).pow 2).mul_const (k/2) using 1
    ring
  simpa using strip_major hD h0 hd (by norm_num) h
    (Set.left_mem_Icc.mpr zero_le_one) (by norm_num; linarith)

end Pulse

end Kondo
