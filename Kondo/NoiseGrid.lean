module

public import Kondo.NoiseEquation
public import Kondo.NoiseTable

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Noise

open Kondo.Flow

open Kondo.Wick Gas Real

variable {V : Type} [Fintype V] {J : V → V → ℝ}
  {n : ℕ} {dt T : ℝ}

/-- Uniform in the number of time steps. The condition on the perturbation is
on coefficients in the Wick equation, without an extra time-ordering factor. -/
theorem grid_bound (E : Levels (oneBody J)) (ht : 0 < T) (hn : 0 < n) {r : ℝ} (hr : 0 < r)
    (S : Finset (List (Gas.Field (Slot V n))))
    (k : Gas.Field (Slot V n) → List (Gas.Field (Slot V n)) → ℝ)
    (G : List (Gas.Field (Slot V n)) → ℝ)
    (hw : ∀ x, ∑ w ∈ S, |k x w| * (2+r)^w.length ≤ r/2)
    (hs : Skew G)
    (he : ∀ x W, G (x::W) = cut (kernel (onGrid E T n)) x W G +
      ∑ w ∈ S, k x w * G (w++W)) (A : List (Gas.Field (Slot V n))) :
    |G A| ≤ |G []| * (2+r)^A.length :=
  (on_grid E ht hn).odd (by norm_num) hr (pairing_skew _) hs S k hw he A

end Noise

end Kondo
