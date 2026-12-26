module

public import Kondo.ConeDouble
public import Kondo.GramBudget

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Pulse

open Choi Fold

variable {V : Type} [Fintype V] {o : V → ℕ} {J : V → V → ℝ}
  {A X Y : Op V} {g u a t r : ℝ}

theorem label_total (J : V → V → ℝ) (h : ∀ i, ∑ j, fare J i j ≤ 2)
    (i : Label V) : ∑ j : Label V, fare J i.1 j.1 ≤ 8 := by
  rw [label_sum (fare J i.1)]
  linarith only [h i.1]

end Pulse

end Kondo
