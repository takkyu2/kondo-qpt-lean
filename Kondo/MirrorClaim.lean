module

public import Kondo.Deform

@[expose] public section

noncomputable section

open Classical Matrix Finset
open scoped Matrix

namespace Kondo

namespace Mirror

variable {V W : Type} [Fintype V] [Fintype W] {l r : W → V}
  (h : Function.Bijective (Sum.elim l r))

variable {J K : V → V → ℝ} {F G H' : V → Op V} {A B : W → Op W}
  {u v w : Config V → ℝ}

variable {η f a b : V → ℝ} {Z : Atom}

theorem min_vector {A : Op V} (ha : Aᵀ = A) :
    ∃ v : Config V → ℝ, v ⬝ᵥ v = 1 ∧ v ⬝ᵥ A *ᵥ v = minEnergy A := by
  obtain ⟨L⟩ := Levels.exists_of_symm ha
  obtain ⟨i,hi⟩ := L.at_bottom
  refine ⟨L.U.col i,L.sample_one i,?_⟩
  have he := L.sample i A
  rwa [L.rep_self,diagonal_apply_eq,hi,← L.avg_energy,← L.eq_min,expect_apply,
    L.sample_one,div_one,eq_comm] at he

theorem test_vector (A : Op V) (hv : v ⬝ᵥ v = 1) : minEnergy A ≤ v ⬝ᵥ A *ᵥ v := by
  have ht := minEnergy_le A (expect_state (unit_nonzero hv))
  rwa [expect_apply,hv,div_one] at ht

include h in
theorem energy (hk : RefKernel l r K)
    (he : ∀ i, η (r i) = -η (l i)) (hf : duplicate l r f a b) :
    minEnergy (bentSpin K η a) + minEnergy (bentSpin K η b) ≤ 2*minEnergy (bentSpin K η f) := by
  obtain ⟨v,hv,hm⟩ := min_vector (bentSpin_trans K η f)
  obtain ⟨u,w,hc,hu,hw⟩ := make_copies h v
  rw [← hm]
  exact (add_le_add (test_vector _ (hu.trans hv))
    (test_vector _ (hw.trans hv))).trans (bentSpin_copy h hc hk he hf)

end Mirror

theorem mirror_energy {V : Type} [Fintype V] {W : Type} [Fintype W] (K : V → V → ℝ) (η f a b : V → ℝ)
    (l r : W → V) (h : Function.Bijective (Sum.elim l r))
    (hs : ∀ i j, K i j = K j i) (hi : ∀ i j, K (r i) (r j) = K (l i) (l j))
    (hk : (Matrix.of fun i j => K (l i) (r j)).PosSemidef)
    (he : ∀ i, η (r i) = -η (l i))
    (ha : ∀ i, a (l i) = f (l i) ∧ a (r i) = f (l i))
    (hb : ∀ i, b (l i) = f (r i) ∧ b (r i) = f (r i)) :
    minEnergy (bentSpin K η a) + minEnergy (bentSpin K η b) ≤ 2*minEnergy (bentSpin K η f) := by
  exact Mirror.energy h ⟨hs,hi,hk⟩ he
    ⟨fun i => (ha i).1,fun i => (ha i).2,fun i => (hb i).1,fun i => (hb i).2⟩

end Kondo
