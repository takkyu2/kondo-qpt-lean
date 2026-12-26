module

public import Kondo.DuoFlow
public import Kondo.SliceCap

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Pulse



variable {V T : Type} [Fintype V] [Fintype T] {o : T → ℕ}
  {A : Op V} {C : T → Op V} {t k d : ℝ} {i j : T}

theorem first_cap (o : T → ℕ) (ht : 0 ≤ t)
    (h : ∀ s ∈ Set.Icc (0:ℝ) 1, Cap (moving A C t i s) k)
    {x : ℝ} (hx : x ∈ Set.Icc (0:ℝ) 1) :
    Cap (singletonFlow A C o t i x) ((1-x) * (t*k)) := by
  have hd (s : ℝ) : HasDerivAt (singletonFlow A C o t i) ((-t) • moving A C t i s) s :=
    strip_first o A C t i s
  apply strip_linear hd (flow_one A C o t i) _ hx
  exact fun s hs => by simpa only [abs_neg,abs_of_nonneg ht] using (h s hs).scale (-t)

theorem second_cap (ho : Function.Injective o) (ht : 0 ≤ t)
    (hi : ∀ s ∈ Set.Icc (0:ℝ) 1, Cap (moving A C t i s) k)
    (hj : ∀ s ∈ Set.Icc (0:ℝ) 1, Cap (moving A C t j s) k) :
    Cap (doubleFlow A C o t i j 0) ((t*k)^2) := by
  rw [show (t*k)^2 = 2*(t*k)^2/2 by ring]
  apply strip_square (flow_deriv ho A C t i j) (flow_two A C o t i j) (by positivity)
  intro s hs
  apply (((((hi s hs).mul (first_cap o ht hj hs)).sub
    ((hj s hs).mul (first_cap o ht hi hs))).scale (-t))).mono
  rw [abs_neg,abs_of_nonneg ht]
  exact le_of_eq (by ring)

end Pulse

end Kondo
