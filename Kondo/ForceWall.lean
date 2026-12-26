module

public import Kondo.FieldWire
public import Kondo.WallTest

@[expose] public section

noncomputable section

open Classical Matrix Finset
open scoped Matrix

namespace Kondo

namespace Clifford

open Mirror

variable {V W : Type} [Fintype V] [Fintype W] {l r : W → V}
  {J : V → V → ℝ} {η : V → ℝ} {σ : W → ℝ}
  (hw : Wall J η l r σ) (hp : bipartite J η)

theorem reflect (o : V → ℕ) (ho : Function.Injective o)
    (hj : ∀ i j, J i j = J j i) (g u : ℝ)
    {f k a b p q : V → ℝ} (hf : copy l r f a b) (hk : copy l r k p q)
    (hc : bipartite J η) (hs : Wall J η l r σ) :
    minEnergy (field o J g u a p) + minEnergy (field o J g u b q) ≤
      2 * minEnergy (field o J g u f k) := by
  simp only [order_min ho (priority_inj hs.sides)]
  exact exchange hs hc hj g u hf hk

end Clifford

end Kondo
