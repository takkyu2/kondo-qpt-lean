module

public import Kondo.TrailCenter
public import Kondo.TrailErase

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

open Polymer
variable {f k : V → ℝ}

theorem seam_center (m : Mild o J g u a) (m' : Mild o K g u a)
    (hf : faint f) (hk : faint k) (B : Finset V)
    (hb : ∀ i ∉ B, ∀ j ∉ B, J i j = K i j) (he : ∀ i ∉ B, f i = k i) :
    Below (slabCenter o (H o J g u) a f)
      (Real.exp (6/25 * B.card) • slabCenter o (H o K g u) a k) := by
  have hs := (system m).seam (system m') (ordering_injective _) (dilute m hf)
    (dilute m' hk) (seam_input m m' hb he)
  have hh (M : V → V → ℝ) (z : V → ℝ) (h : Mild o M g u a) :
      assemble (ordering (Label V)) (Polymer.total (system h).path) ((1/4:ℝ) • strengths z) =
        slabCenter o (H o M g u) a z := by
    rw [slab_assemble _ _ h.pos]
    change assemble _ (Polymer.total (profile o M g u a)) _ = _
    rw [profile_sum _ h.sym]
  dsimp only at hs
  rw [hh J f m,hh K k m'] at hs
  refine hs.trans ((Below.nonneg (positive_center m' hk)).price (Real.exp_le_exp.mpr ?_))
  have hh' := add_le_add (mul_le_mul_of_nonneg_left (loss m hf B) (by norm_num : (0:ℝ) ≤ 3))
    (mul_le_mul_of_nonneg_left (loss m' hk B) (by norm_num : (0:ℝ) ≤ 3))
  rw [show 3 * (1/25 * (B.card:ℝ)) + 3 * (1/25 * B.card) = (6/25:ℝ) * B.card by ring] at hh'
  convert! hh' using 1
  congr! 8

theorem slab_positive (m : Mild o J g u a) (hf : faint f) :
    0 < minEnergy (slabStep o (H o J g u) a f) := by
  let A := H o J g u
  let X := slabStep o A a f
  let B := slabHeat A (a/2)
  have ht : Aᵀ = A := H_trans _ _ _ _ m.sym
  have he : Xᵀ = X := transfer_symm _ _ _ _
  obtain ⟨v,hv,hx⟩ := min_vector he
  have hw : B *ᵥ v ≠ 0 := by
    intro h
    have hc : slabHeat A (-(a/2)) * B = 1 := by
      simp [B,slabHeat,neg_smul,exp_cancel']
    have ho := congrArg (fun w => slabHeat A (-(a/2)) *ᵥ w) h
    simp only [mulVec_mulVec,hc,one_mulVec,mulVec_zero] at ho
    exact hv ho
  have hl := (positive_center m hf).trans_le (minEnergy_le _ (expect_state hw))
  change 0 < minEnergy X
  rw [← energy_of_eigen hv hx,expect_apply,div_pos_iff_of_pos_right (self_pos hv)]
  rw [expect_apply,div_pos_iff_of_pos_right (self_pos hw)] at hl
  have hb : X = Bᵀ * slabCenter o A a f * B := by
    rw [show Bᵀ = B from slabHeat_t ht _]
    exact slab_undress o ht a f
  rw [hb,← mulVec_mulVec,← mulVec_mulVec,dotProduct_mulVec v Bᵀ,
    ← mulVec_transpose,transpose_transpose]
  exact hl

end Growth

end Kondo
