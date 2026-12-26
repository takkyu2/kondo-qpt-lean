module

public import Kondo.PhysLeg
public import Kondo.BitUnit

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

def amplitude (d : W → ℝ) (j : Label W) := Real.sqrt (d j.1)

theorem cross_eq (d : W → ℝ) (hd : ∀ i, 0 ≤ d i) :
    crossing (amplitude d) (leg (ordering W)) = coupling d := by
  simp only [crossing,coupling,Fintype.sum_prod_type,Fintype.sum_bool,amplitude,
    Real.sq_sqrt (hd _),leg,Bool.false_eq_true,↓reduceIte,smul_add,line]

theorem turn_H (hj : ∀ i j, J i j = J j i) (g u : ℝ) :
    let B := -H (ordering W) (partJ J l) g u
    let q := amplitude (wallJ J η l r σ)
    turnU hw hp * (-H (priority hw.sides) J g u) =
      (drift B B + crossing q (leg (ordering W))) * turnU hw hp := by
  dsimp only
  apply turn_mult
  intro v
  have hl : ∀ i j, partJ J l i j = partJ J l j i := fun i j => hj _ _
  rw [cross_eq (wallJ J η l r σ) hw.cut,add_mulVec,drift_action,coupling_move,neg_mulVec,map_neg,
    reshape_H hw hp hj,transpose_neg,H_trans _ _ _ _ hl,neg_mul,mul_neg,
    ← map_add]
  congr 1
  abel

omit [Fintype W] in
theorem wire_leg {o p : V → ℕ} (ho : Function.Injective o) (hi : Function.Injective p)
    {θ : V → ℝ} (ht : ∀ i, θ i * θ i = 1) (i : Label V) :
    wire o p ht (leg o i) = θ i.1 • leg p i := by
  simp only [leg]
  split <;> simp only [wire_t,wire_c ho hi ht,transpose_smul]

end Pulse

end Kondo
