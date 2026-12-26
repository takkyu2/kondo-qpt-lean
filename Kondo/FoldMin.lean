module

public import Kondo.Seam

@[expose] public section

noncomputable section

open Classical Matrix Finset
open scoped Matrix

namespace Kondo

namespace Mirror

variable {V W : Type} [Fintype V] [Fintype W] {l r : W → V}
  (h : Function.Bijective (Sum.elim l r))

variable {J K : V → V → ℝ} {η f a b : V → ℝ} {σ : W → ℝ} {d : ℝ}

def weights (f : V → ℝ) := Finset.univ.image f

def options (f : V → ℝ) : Finset (V → ℝ) :=
  Finset.univ.image (fun a : V → ↥(weights f) => fun i => (a i).val)

theorem available : a ∈ options f ↔ ∀ i, a i ∈ weights f := by
  constructor
  · intro ha
    obtain ⟨g,_,rfl⟩ := mem_image.mp ha
    exact fun i => (g i).property
  intro ha
  exact mem_image.mpr ⟨fun i => ⟨a i,ha i⟩,mem_univ _,rfl⟩

theorem initial (f : V → ℝ) : f ∈ options f :=
  available.mpr fun i => mem_image_of_mem f (mem_univ i)

omit [Fintype W] in
include h in
theorem children (ha : duplicate l r a b f) {p : V → ℝ} (hp : a ∈ options p) :
    b ∈ options p ∧ f ∈ options p := by
  rw [available,available]
  rw [available] at hp
  constructor <;> intro i <;> obtain ⟨i,rfl⟩ := h.2 i <;> cases i <;>
    simp only [Sum.elim_inl,Sum.elim_inr,ha.1,ha.2.1,ha.2.2.1,ha.2.2.2] <;> exact hp _

theorem min_bad (E D : (V → ℝ) → ℝ) (f : V → ℝ) :
    ∃ z ∈ options f, E z ≤ E f ∧ ∀ a ∈ options f, ∀ b ∈ options f,
      E a + E b ≤ 2*E z → 2*D z ≤ D a + D b := by
  obtain ⟨p,hp,hq⟩ := exists_min_image (options f) E ⟨f,initial f⟩
  let t := (options f).filter fun x => E x = E p
  obtain ⟨z,hz,hd⟩ := exists_min_image t D ⟨p,mem_filter.mpr ⟨hp,rfl⟩⟩
  obtain ⟨hz1,hz2⟩ := mem_filter.mp hz
  refine ⟨z,hz1,hz2.trans_le (hq _ (initial f)),?_⟩
  intro a ha b hb he
  have h1 := hq _ ha
  have h2 := hq _ hb
  have h3 := hd a (mem_filter.mpr ⟨ha,by linarith⟩)
  have h4 := hd b (mem_filter.mpr ⟨hb,by linarith⟩)
  linarith

theorem Wall.drop (hw : Wall J η l r σ) (hj : ∀ i j, J i j = J j i)
    (hc : duplicate l r f a b) (i : W) (hi : J (l i) (r i) ≠ 0)
    (hf : f (l i) ≠ f (r i)) :
    edges J a + edges J b < 2 * edges J f := by
  have ha := hw.no_cross (f := a) (fun k => (hc.1 k).trans (hc.2.1 k).symm)
  have hb := hw.no_cross (f := b) (fun k => (hc.2.2.1 k).trans (hc.2.2.2 k).symm)
  simp only [hw.edge_sum hj,ha,hb,show a ∘ l = f ∘ l from funext hc.1,
    show a ∘ r = f ∘ l from funext hc.2.1,show b ∘ l = f ∘ r from funext hc.2.2.1,
    show b ∘ r = f ∘ r from funext hc.2.2.2]
  linarith only [cross_pos i hi hf]

end Mirror

end Kondo
