module

public import Kondo.CeilBill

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

theorem Fits.used_cost (h : Fits c π r v) (q : Bool) (x : X)
    (ha : 0 ≤ a) (hT : 0 ≤ T) (ht : ∀ i, 0 ≤ t i) (tr : Travels π s t P)
    (hf : ∀ u, P S (addAt x (some u) f) (axis u) T)
    (h0 : |v.base true (addAt x none f) W| ≤ a * vol S)
    (hb : ∀ {S f T}, P S f 0 T → |v.base q f W| ≤ a * vol S * T)
    (hu : OpenCost v s a r q W) :
    |v.base q (used x f) W| ≤ a * vol S * bill c π r T t x := by
  rw [View.used_eq]
  have hs := abs_dir (h.exchange x) fun u => h.exchange_pair q x u ha hT ht tr (hf u) hb hu
  have he := mul_le_mul (h.field q x) h0 (abs_nonneg _) h.hp
  rw [← abs_mul] at he
  refine (abs_sub _ _).trans ((add_le_add he hs).trans_eq ?_)
  unfold bill
  ring

end Gas

end Kondo
