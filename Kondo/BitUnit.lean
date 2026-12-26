module

public import Kondo.BitInter
public import Kondo.PhysWall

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

def turnU := Choi.move (unfoldSpace hw hp)

theorem dot_turn (x y : Config V → ℝ) :
    (turnU hw hp *ᵥ x) ⬝ᵥ (turnU hw hp *ᵥ y) = x ⬝ᵥ y := by
  rw [turnU,Choi.move_apply,Choi.move_apply,← reshape_pair hw hp x y]
  change (∑ i : Config W × Config W, reshape hw hp x i.1 i.2 * reshape hw hp y i.1 i.2) =
    Mirror.pair (reshape hw hp x) (reshape hw hp y)
  rw [Fintype.sum_prod_type,Mirror.pair,trace,sum_comm]
  simp only [Matrix.diag_apply,Matrix.mul_apply,transpose_apply]

theorem turnU_left : (turnU hw hp)ᵀ * turnU hw hp = 1 := by
  ext i j
  have hh := dot_turn hw hp (Pi.single i 1) (Pi.single j 1)
  simpa [Matrix.mul_apply,Matrix.one_apply,mulVec,dotProduct,Pi.single_apply,eq_comm] using hh

theorem turnU_right : turnU hw hp * (turnU hw hp)ᵀ = 1 := by
  have hi : turnU hw hp * Choi.move (unfoldSpace hw hp).symm = 1 := Choi.move_id _
  have ht : (turnU hw hp)ᵀ = Choi.move (unfoldSpace hw hp).symm := by
    rw [← Matrix.mul_one (turnU hw hp)ᵀ,← hi,← Matrix.mul_assoc,turnU_left,Matrix.one_mul]
  rw [ht,hi]

theorem turn_mult {X : Op V} {Y : Duo (Config W)}
    (h : ∀ v, flatten _ (reshape hw hp (X *ᵥ v)) = Y *ᵥ flatten _ (reshape hw hp v)) :
    turnU hw hp * X = Y * turnU hw hp := by
  apply mulVec_injective
  funext v
  rw [← mulVec_mulVec,← mulVec_mulVec,turnU,Choi.move_apply,Choi.move_apply]
  exact h v

end Pulse

end Kondo
