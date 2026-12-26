module

public import Kondo.CutCAR

@[expose] public section

noncomputable section

open Classical Matrix Finset
open scoped Matrix

namespace Kondo

namespace Clifford

open Mirror

variable {V W : Type} [Fintype V] [Fintype W] {l r : W → V}
  {J : V → V → ℝ} {η : V → ℝ} {σ : W → ℝ}
  (hw : Wall J η l r σ) (hp : bipartite J η)

def partJ (J : V → V → ℝ) (l : W → V) := fun i j => J (l i) (l j)
def wallJ (J : V → V → ℝ) (η : V → ℝ) (l r : W → V) (σ : W → ℝ) :=
  fun i => η (l i)*σ i*J (l i) (r i)

def jump (d : W → ℝ) (X : Op W) :=
  ∑ i, ∑ s : Bool, d i • exchangeEdge X i s

theorem channel_decomp (hj : ∀ i j, J i j = J j i) (v : Config V → ℝ) :
    reshape hw hp (kinetic (priority hw.sides) J *ᵥ v) =
      kinetic (ordering W) (partJ J l) * reshape hw hp v +
      reshape hw hp v * kinetic (ordering W) (partJ J l) -
      jump (wallJ J η l r σ) (reshape hw hp v) := by
  have off (o : V → ℕ) :
      kinetic o J = -∑ i, ∑ j, J i j • (∑ s, splitHop o i j s) := by
    simp only [kinetic,Finset.smul_sum,splitHop]
  rw [off,partition hj hw]
  simp only [← sum_add_distrib,Finset.smul_sum,neg_mulVec,map_neg]
  simp only [add_mulVec,sum_mulVec,map_sum,map_add,turn_first hw hp,turn_last hw hp,
    turn_cross hw hp]
  simp only [kinetic,neg_mul,mul_neg,Finset.sum_mul,Finset.mul_sum,partJ,jump,
    wallJ,splitHop,sum_add_distrib]
  abel

end Clifford

end Kondo
