module

public import Kondo.EdgeField

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Warm

open Pulse

variable {V : Type} [Fintype V] {P : ℝ → Op V} {A B C D X Y N : Op V}
  {o : V → ℕ} {η : V → ℝ} {n m k : ℕ} {a b c d u v x y τ T : ℝ}

open Mirror

theorem scaled {J : V → V → ℝ} (η : V → ℝ) (a : ℝ) (o : V → ℕ) (A : Op V) (n : ℕ)
    (he : ∀ f : V → ℝ, trace ((slabStep o A a (twist J η f))^(n+1))^2 ≤
      Real.exp (((↑(n+1:ℕ)):ℝ)/a^2 * edges J f / 2) * trace ((slabStep o A a 0)^(n+1))^2)
    (f : V → ℝ) (s : ℝ) :
    trace (slabStep o A a (s • twist J η f) ^ (n+1)) ^ 2 ≤
      Real.exp (2*(n+1:ℝ)*(edges J f/(4*a^2))*s^2) * trace (slabStep o A a 0 ^ (n+1)) ^ 2 := by
  have hh := he (s • f)
  rw [twist_scale,edges_scale] at hh
  push_cast at hh
  convert hh using 3
  ring

end Warm

end Kondo
