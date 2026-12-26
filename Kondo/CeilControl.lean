module

public import Kondo.CeilScale

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Gas

open Kondo.Flow

variable {X V : Type} [Fintype X] [Fintype V] {π : X → V} {F L : X → X → ℝ}
  {g B σ dt β : ℝ} {J : X → Dir → ℝ} {u : Response J F L}

theorem Range.criterion (k : Range g B dt β) (p : Propagators π F L B (band B g) dt β)
    (hj : ∀ x a, |J x a| ≤ dt*g)
    (he : ∀ q x, |u.field q x| ≤ dt*g^3) :
    ∃ c, Criterion c π (width B g) (8*width B g) u := by
  obtain ⟨K,D,h⟩ := (k.raw p).stable
  have hw := k.width_pos
  have hx (o : Bool) (x y : X) : |orientKernel (F-L) o x y| ≤ guardH F L x y := by
    cases o
    · exact le_add_of_nonneg_right (abs_nonneg _)
    exact le_add_of_nonneg_left (abs_nonneg _)
  exact ⟨_,⟨⟨h,hj,he,hx⟩,by positivity,by linarith,k.low p⟩⟩

variable {N : Type} [Fintype N] {s : Spins π} {f₀ f : Obs X} {S : Finset V}

theorem Range.control (k : Range g B dt β) (p : Propagators π F L B (band B g) dt β)
    (hj : ∀ x a, |J x a| ≤ dt*g)
    (he : ∀ q x, |u.field q x| ≤ dt*g^3)
    (hf₀ : Good s ∅ f₀) (hb : f₀ (blank X Mark) = 1)
    (hv : ∀ q, |u.val q f₀ []| ≤ 1) (A : Wick.Factor N (diagonalSpin L) (width B g))
    (q : Bool) (hf : Good s S f) : |u.val q f []| ≤ vol S := by
  obtain ⟨c,h⟩ := k.criterion p hj he
  exact h.spin hf₀ hb hv A.gram q hf

end Gas

end Kondo
