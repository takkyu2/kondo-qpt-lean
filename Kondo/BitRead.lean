module

public import Kondo.BitLegMap
public import Kondo.BitHam
public import Kondo.BitScore

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Pulse

open Choi Fold Clifford Mirror

variable {V W : Type} [Fintype V] [Fintype W] {l r : W → V}
  {J : V → V → ℝ} {η : V → ℝ} {σ : W → ℝ}
  (hw : Wall J η l r σ) (hp : bipartite J η)

def halfH (J : V → V → ℝ) (l : W → V) (g u : ℝ) (_ : Bool) :=
  -H (ordering W) (partJ J l) g u

def scan (J : V → V → ℝ) (η : V → ℝ) (l r : W → V) (σ : W → ℝ)
    (g u t : ℝ) (n : ℕ) (p : Bool → Bool → Label W → ℝ) (a b : Bool) :=
  score (amplitude (wallJ J η l r σ)) (halfH J l g u)
    (leg (ordering W)) t n p a b

include hp in
theorem scan_eq (hj : ∀ i j, J i j = J j i) (g u t : ℝ) {n : ℕ} (hn : n ≠ 0)
    {p : Bool → Bool → Label W → ℝ} {a b : Bool} (w : V → ℝ)
    (hl : p a b = strengths (w ∘ l)) (hr : p b a = strengths (-(w ∘ r))) :
    scan J η l r σ g u t n p a b = trStep (priority hw.sides) J g u t n w := by
  apply score_trace (labels hw.sides) (ordering_injective (Label V))
    (turnU_left hw hp) (turnU_right hw hp) (blockP_sq (V := W)) (blockP_t (V := W)) (twist_sq hw hp)
    (blockP_leg (V := W)) (fun i => blockP_right (leg (ordering W) i)) (map_l hw hp) (map_r hw hp)
    (blockP_even (partJ J l) g u _) (blockP_cross (amplitude (wallJ J η l r σ))) (turn_H hw hp hj g u)
    (strengths w) t hn
  · rwa [strengths_l]
  · rwa [strengths_r]

end Pulse

end Kondo
