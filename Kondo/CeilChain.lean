module

public import Kondo.CeilPair

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Gas

open Kondo.Flow

open Kondo.Wick

variable {X V : Type} [Fintype X] {π : X → V} {J : X → Dir → ℝ}
  {F L : X → X → ℝ} {r d e a m T : ℝ} {s : Spins π} {S R B : Finset V}
  {f : Obs X} {p : Tag} {W : List (Field X)} {i : V} {t : V → ℝ}
  {v : View J F L}

variable {c : Rates X V}
variable {P : Finset V → Obs X → Tag → ℝ → Prop}

theorem Fits.chains (h : Fits c π r v) (q : Bool) (x y : X)
    (ha : 0 ≤ a) (hT : 0 ≤ T) (ht : ∀ i, 0 ≤ t i) (tr : Travels π s t P)
    (hf : P S f p T) (hb : ∀ {S f T}, P S f 0 T → |v.base q f W| ≤ a * vol S * T)
    (hu : OpenCost v s a r q W) :
    |v.pair q x y p f W| ≤ a * vol S *
      ((if p = 0 then 2*c.H x y*T else 0) + turnCost c π r T t x y) := by
  induction f using (measure (fun f : Obs X => (active f).card)).wf.induction
      generalizing x S p T with
  | _ f ih =>
    apply h.forward_pair q x y ha hT ht tr hf hb hu
    intro z u hz
    have hn := add_nonneg hT (ht (π z))
    refine (ih _ (active_add hz) z hn (tr.add hf z u)).trans ?_
    apply mul_le_mul_of_nonneg_left _ (mul_nonneg ha (vol_pos _).le)
    apply le_trans _ (h.turn_tube hn z y)
    apply add_le_add_left
    split
    · exact le_rfl
    exact mul_nonneg (mul_nonneg (by norm_num) (h.H0 _ _)) hn

/-- The trace of a single Pauli vertex vanishes. Only returns with
at least two exchanges and the open two-leg contribution remain. -/
theorem Fits.exchange_pair (h : Fits c π r v) (q : Bool) (x : X) (u : Dir)
    (ha : 0 ≤ a) (hT : 0 ≤ T) (ht : ∀ i, 0 ≤ t i) (tr : Travels π s t P)
    (hf : P S f (axis u) T)
    (hb : ∀ {S f T}, P S f 0 T → |v.base q f W| ≤ a * vol S * T)
    (hu : OpenCost v s a r q W) :
    |v.pair q x x (axis u) f W| ≤ a * vol S * turnCost c π r T t x x := by
  simpa only [axis_ne,↓reduceIte,zero_add] using h.chains q x x ha hT ht tr hf hb hu

end Gas

end Kondo
