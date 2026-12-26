module

public import Kondo.ScoreCopy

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

def component (η f : V → ℝ) (Z : Atom) (i : V) :=
  η i • atSite i Z - f i • (1 : Op V)

def duplicate (l r : W → V) (f a b : V → ℝ) :=
  (∀ i, a (l i) = f (l i)) ∧ (∀ i, a (r i) = f (l i)) ∧
    (∀ i, b (l i) = f (r i)) ∧ (∀ i, b (r i) = f (r i))

theorem fields (he : ∀ i, η (r i) = -η (l i)) (hz : skew Z) (f : V → ℝ) :
    Mapped h (component η f Z)
      (component (η ∘ l) (f ∘ l) Z) (component (η ∘ l) (f ∘ r) Z) := by
  intro v i
  simp only [component,Function.comp_apply,sub_mulVec,smul_mulVec,one_mulVec,
    map_sub,map_smul,m_left,m_right h i hz,sub_mul,mul_sub,smul_mul_assoc,
    mul_smul_comm,one_mul,mul_one]
  simp [he]

theorem good_component (η f : V → ℝ)
    (hz : Zᵀ = Z ∨ Zᵀ = -Z ∧ f = 0) :
    usual (component η f Z) := by
  intro i j
  rcases hz with hz|⟨hz,rfl⟩
  · simp only [component,transpose_sub,transpose_smul,transpose_one,lift_transpose,hz]
  have ht (i : V) : atSite i (-Z) = -atSite i Z := by simp
  simp only [component,Pi.zero_apply,zero_smul,sub_zero,transpose_smul,lift_transpose,
    hz,ht,smul_neg,neg_mul,mul_neg]

theorem component_copy (hc : Copies h v u w) (hk : RefKernel l r K)
    (he : ∀ i, η (r i) = -η (l i)) (hf : duplicate l r f a b)
    (hz : skew Z) (ht : Zᵀ = Z ∨ Zᵀ = -Z ∧ f = 0) :
    2*(v ⬝ᵥ score K (component η f Z) *ᵥ v) ≤
      u ⬝ᵥ score K (component η a Z) *ᵥ u + w ⬝ᵥ score K (component η b Z) *ᵥ w := by
  have ha := fields h he hz a
  have hb := fields h he hz b
  rw [show a ∘ l = f ∘ l from funext hf.1,show a ∘ r = f ∘ l from funext hf.2.1] at ha
  rw [show b ∘ l = f ∘ r from funext hf.2.2.1,show b ∘ r = f ∘ r from funext hf.2.2.2] at hb
  have hs (x : W → V) : Zᵀ = Z ∨ Zᵀ = -Z ∧ f ∘ x = 0 :=
    ht.imp_right fun h' => ⟨h'.1,by rw [h'.2]; rfl⟩
  exact score_copy h hc hk (fields h he hz f) ha hb
    (good_component _ _ (hs l)) (good_component _ _ (hs r))

end Mirror

end Kondo
