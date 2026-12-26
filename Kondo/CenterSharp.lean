module

public import Kondo.CenterRead
public import Kondo.HubPair

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Gas.Hub

open Kondo.Flow

open Kondo.Wick Kondo.Gas

variable {X V : Type} [Fintype X] {π : X → V} {J : X → Dir → ℝ}
  {F L K : X → X → ℝ} {u r e m a T : ℝ} {s : Spins π} {S : Finset V}
  {f : Obs X} {W A : List (Field X)} {v : View J F L} {c : Rates X V}
  {q o t : Bool} {x y : X} {B : Series X}
  {D : Module.End ℝ (List (Field X) → ℝ)} {ε k M l b α β : ℝ}
  {G : List (Field X) → ℝ} {C : Field X → Field X → ℝ}
  {p : Routes X} {d : Tariff r} {h : Pack s}
  {U : Pack s → List (Field X) → ℝ} {z : X}
  {P : X → Routes X}

theorem Half.sharp (k : Half c π r u v) (hc : Budget c P r u b) : Sharp c π r u v := by
  refine ⟨k.toStage, fun hm hu q hf hw => k.join hc hm hu q hf hw, ?_, ?_⟩
  · intro s S f hu q hf o x t
    have hr := k.pos
    have hv := vol_pos S
    refine (centered_toss _ _ _ _ _ _ _ _ (k.high o x)
      (fun z => k.empty hc hu q hf o z t)).trans ?_
    rw [← Finset.sum_mul]
    linarith only [mul_le_mul_of_nonneg_left (hc.high x) (mul_nonneg hv.le hr.le)]
  intro s f hu hf q o x t
  refine (centered_toss L o x t _ _ (fun z => |orientKernel L o x z|) _ (fun _ => le_rfl)
    (fun z => k.empty hc hu q hf o z t)).trans ?_
  rw [← Finset.sum_mul,vol,card_empty,pow_zero,one_mul]
  have hp : 0 ≤ ∑ y, |orientKernel L o x y| := sum_nonneg fun _ _ => abs_nonneg _
  linarith only [mul_le_mul_of_nonneg_right hc.low (mul_nonneg k.pos.le hp)]

end Gas.Hub

end Kondo
