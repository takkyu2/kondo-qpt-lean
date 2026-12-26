module

public import Kondo.CeilToll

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

theorem Stable.path_step (h : Stable c π r) (ht : ∀ i, 0 ≤ t i) (x y : X) :
    path π c.H c.K t x y + 12*c.j*(∑ z, c.H x z * path π c.K c.K t z y) ≤
      path π c.K c.K t x y := by
  unfold path
  simp only [Finset.mul_sum]
  rw [sum_comm (s := univ) (t := univ),← sum_add_distrib]
  refine sum_le_sum fun z _ => ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (h.chain x z)
    (mul_nonneg (ht _) (h.K0 _ _)))
  rw [add_mul,Finset.mul_sum,Finset.sum_mul]
  apply le_of_eq
  exact congrArg (_ + ·) (sum_congr rfl fun _ _ => by ring)

def tube (c : Rates X V) (π : X → V) (r T : ℝ) (t : V → ℝ) (x y : X) :=
  8*r^2 + 2*c.K x y*T + 24*c.j * path π c.K c.K t x y

def turnCost (c : Rates X V) (π : X → V) (r T : ℝ) (t : V → ℝ) (x y : X) :=
  8*r^2 + 24*c.j * ((∑ z, c.H x z * c.K z y)*T + path π c.K c.K t x y)

theorem Stable.tube_nn (h : Stable c π r) (ht : ∀ i, 0 ≤ t i) (hT : 0 ≤ T) (x y : X) :
    0 ≤ tube c π r T t x y := by
  have := h.jp
  have := h.K0 x y
  have := h.path_nn ht x y
  unfold tube
  positivity

theorem Stable.turn_tube (h : Stable c π r) (hT : 0 ≤ T) (x y : X) :
    2*c.H x y*T + turnCost c π r T t x y ≤ tube c π r T t x y := by
  unfold turnCost tube
  linarith only [mul_le_mul_of_nonneg_right (h.chain x y) hT]

end Gas

end Kondo
