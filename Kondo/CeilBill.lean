module

public import Kondo.CeilChain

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

def bill (c : Rates X V) (π : X → V) (r T : ℝ) (t : V → ℝ) (x : X) :=
  c.h + 3*c.j*turnCost c π r T t x x

theorem Stable.bill_site (h : Stable c π r) (hT : 0 ≤ T) (t : V → ℝ) (i : V) :
    2 * (∑ x ∈ slots π i, bill c π r T t x) ≤
      baseCost c π r i + roundTrip c π (fun _ => 1) i * T + roundTrip c π t i := by
  unfold baseCost roundTrip
  rw [Finset.mul_sum,Finset.mul_sum,Finset.mul_sum,Finset.sum_mul,Finset.mul_sum,
    ← sum_add_distrib,← sum_add_distrib]
  refine sum_le_sum fun x _ => ?_
  have he : (∑ z, c.H x z * c.K z x) ≤ path π c.K c.K (fun _ => 1) x x :=
    sum_le_sum fun z _ => by
      rw [one_mul]
      exact mul_le_mul_of_nonneg_right (h.HK x z) (h.K0 z x)
  unfold bill turnCost
  linarith only [mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right he hT) (sq_nonneg c.j)]

theorem Stable.unmarked_site (h : Stable c π r) (i : V) :
    2 * (∑ x ∈ slots π i, bill c π r 1 0 x) ≤ 1/4 := by
  refine (h.bill_site zero_le_one 0 i).trans ?_
  have he : roundTrip c π 0 i = 0 := by simp [roundTrip,path]
  linarith only [h.small i,h.loop i,he,min_le_left (1:ℝ) c.δ]

theorem Stable.charged_site (h : Stable c π r) (B : Finset V) (hi : i ∈ R) :
    2 * (∑ x ∈ slots π i, bill c π r (price c B R) (toll c B) x) ≤ price c B R / 4 := by
  refine (h.bill_site (h.price_nonneg B R) _ i).trans ?_
  linarith only [h.small i,h.cost B i,h.toll_le B i,h.price_mem B hi,h.price_nonneg B R,
    mul_le_mul_of_nonneg_right (h.loop i) (h.price_nonneg B R),min_le_right (1:ℝ) c.δ]

end Gas

end Kondo
