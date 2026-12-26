module

public import Kondo.WallTherm

@[expose] public section

noncomputable section

open Classical Matrix Finset

namespace Kondo

theorem physical_wall {V W : Type} [Fintype V] [Fintype W] (o : V → ℕ)
    (J : V → V → ℝ) (η : V → ℝ) (l r : W → V) (σ : W → ℝ)
    (g u β : ℝ) (f k a b p q : V → ℝ)
    (ho : Function.Injective o) (hj : ∀ i j, J i j = J j i) (hp : bipartite J η)
    (h : Function.Bijective (Sum.elim l r)) (hs : ∀ i, σ i*σ i = 1)
    (hi : ∀ i j, J (r i) (r j) = J (l i) (l j) * (σ i*σ j))
    (hm : ∀ i j, i ≠ j → J (l i) (r j) = 0)
    (hc : ∀ i, 0 ≤ η (l i)*σ i*J (l i) (r i)) (he : ∀ i, η (r i) = -η (l i))
    (hf : Clifford.copy l r f a b) (hk : Clifford.copy l r k p q) (ht : 0 ≤ β) :
    let E := fun x y => minEnergy (Clifford.field o J g u x y)
    let Z := Clifford.partitionF o J g u β
    E a p + E b q ≤ 2*E f k ∧ (Z f k)^2 ≤ Z a p * Z b q := by
  have hw : Mirror.Wall J η l r σ := ⟨h,hs,hi,hm,hc,he⟩
  refine ⟨Clifford.reflect o ho hj g u hf hk hp hw,?_⟩
  simp only [Clifford.order_trace ho (Clifford.priority_inj hw.sides)]
  exact Clifford.square hw hp hj g u ht hf hk

end Kondo
