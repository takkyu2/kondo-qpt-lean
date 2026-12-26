module

public import Kondo.BridgePath

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Gas.Hub

open Kondo.Flow

open Kondo.Wick Kondo.Gas

variable {X V : Type} [Fintype X] {π : X → V} {c : Rates X V}
  {H Q : Matrix X X ℝ} {j h δ B r u b dt g β T : ℝ}
  {P : X → Routes X} {K : X → X → ℝ} {D : V → V → ℝ}

theorem Ladder.swap (d : Ladder c Q B) (x y : X) : Q x y = Q y x := by
  simpa using (congrArg (fun A : Matrix X X ℝ => A y x) d.symm)

theorem Ladder.cross (d : Ladder c Q B) (x y : X) :
    ∑ z, c.H x z*(d.paths z).single y ≤ 3*B := by
  have hp := (sum_nonneg fun z _ => sq_nonneg _).trans (d.small x)
  have he : 2*(∑ z, c.H x z*Q y z) ≤ (∑ z, c.H x z^2) + ∑ z, Q y z^2 := by
    rw [Finset.mul_sum,← sum_add_distrib]
    exact sum_le_sum fun z _ => by linarith only [sq_nonneg (c.H x z - Q y z)]
  change (∑ z, c.H x z*Q y z) ≤ _
  linarith only [he,d.small x,d.sq y,hp]

theorem Ladder.cross' (d : Ladder c Q B) (x y : X) :
    ∑ z, c.H x z*(d.paths y).single z ≤ 3*B := by
  refine Eq.trans_le ?_ (d.cross x y)
  exact sum_congr rfl fun z _ => congrArg (c.H x z * ·) (d.swap z y)

theorem Ladder.joint (d : Ladder c Q B) (x y : X) :
    (∑ z, c.H x z * ∑ v, Q y v*Q v z^2) ≤ 10*B^2 := by
  have hp := (sum_nonneg fun z _ => sq_nonneg _).trans (d.small x)
  have h₁ : (∑ z, ∑ v, c.H x z^2 * Q v z^2) ≤ B*(4*B) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (d.small x) (by positivity))
    rw [Finset.sum_mul]
    refine sum_le_sum fun z _ => ?_
    rw [← Finset.mul_sum]
    apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
    refine Eq.trans_le ?_ (d.sq z)
    exact sum_congr rfl fun v _ => congrArg (· ^ 2) (d.swap v z)
  have h₂ : (∑ z, ∑ v, Q y v^2 * Q v z^2) ≤ 4*B*(4*B) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (d.sq y) (by positivity))
    rw [sum_comm,Finset.sum_mul]
    exact sum_le_sum fun v _ => by
      rw [← Finset.mul_sum];exact mul_le_mul_of_nonneg_left (d.sq v) (sq_nonneg _)
  have he : 2*(∑ z, c.H x z * ∑ v, Q y v*Q v z^2) ≤ B*(4*B) + 4*B*(4*B) := by
    refine le_trans ?_ (add_le_add h₁ h₂)
    simp only [Finset.mul_sum,← sum_add_distrib]
    exact sum_le_sum fun z _ => sum_le_sum fun v _ => by
      linarith only [mul_nonneg (sq_nonneg (c.H x z - Q y v)) (sq_nonneg (Q v z))]
  linarith only [he]

theorem Ladder.split (d : Ladder c Q B) (x y : X) :
    c.j * (∑ z, c.H x z * (d.paths z).both y) ≤ 40960*(c.j*B)^2 := by
  have he : (∑ z, c.H x z * (d.paths z).both y) =
      4096*c.j * (∑ z, c.H x z * ∑ v, Q y v*Q v z^2) := by
    rw [Finset.mul_sum]
    exact sum_congr rfl fun z _ => mul_left_comm _ _ _
  rw [he]
  linarith only [mul_le_mul_of_nonneg_left (d.joint x y) (sq_nonneg c.j)]

end Gas.Hub

end Kondo
