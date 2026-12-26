module

public import Kondo.CeilPath
public import Kondo.CeilLoose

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

theorem Stable.turn_step (h : Stable c π r) (ht : ∀ i, 0 ≤ t i) (x y : X) :
    4*r^2 + 12*c.j * (∑ z, c.H x z * tube c π r (T + t (π z)) t z y) ≤
      turnCost c π r T t x y := by
  have he : (∑ z, c.H x z * tube c π r (T + t (π z)) t z y) =
      (∑ z, c.H x z) * (8*r^2) + (∑ z, c.H x z * c.K z y) * (2*T) +
      (2 * path π c.H c.K t x y + 24*c.j * ∑ z, c.H x z * path π c.K c.K t z y) := by
    rw [Finset.sum_mul,Finset.sum_mul,Finset.mul_sum]
    rw [show 2 * path π c.H c.K t x y =
      ∑ z, 2 * (c.H x z * (t (π z) * c.K z y)) by rw [path,Finset.mul_sum]]
    simp only [← sum_add_distrib]
    exact sum_congr rfl fun z _ => by unfold tube;ring
  rw [he,turnCost]
  linarith only [mul_le_mul_of_nonneg_right (h.row x) (sq_nonneg r),
    sq_nonneg r,mul_le_mul_of_nonneg_left (h.path_step ht x y) h.jp]

theorem Fits.outgoing (h : Fits c π r v) (q : Bool) (x y : X)
    (ha : 0 ≤ a) (hT : 0 ≤ T) (ht : ∀ i, 0 ≤ t i)
    (ih : ∀ z u, addAt z (some u) f ≠ 0 →
      |v.pair q z y (p+axis u) (addAt z (some u) f) W| ≤
       a * vol (insert (π z) S) * tube c π r (T + t (π z)) t z y) :
    |∑ z, (F-L) x z * ∑ u, J z u * cross p (axis u) *
        v.pair q z y (p+axis u) (addAt z (some u) f) W| ≤
      a * vol S * (12*c.j * ∑ z, c.H x z * tube c π r (T + t (π z)) t z y) := by
  have he : ∀ z, |(F-L) x z| ≤ c.H x z := h.high false x
  let U := fun z => tube c π r (T + t (π z)) t z y
  refine le_trans (abs_outer (K := fun z => 3 * c.j * (a * (4*vol S) * U z))
    he (fun z => abs_dir_sg (h.exchange z) (fun u => cross_abs p (axis u)) (fun u => ?_))) ?_
  · have hu : 0 ≤ U z := h.tube_nn ht (add_nonneg hT (ht _)) _ _
    by_cases hz : addAt z (some u) f = 0
    · have := vol_pos S
      rw [hz,View.pair_zero,abs_zero]
      positivity
    exact (ih z u hz).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (vol_insert _ _) ha) hu)
  · rw [Finset.mul_sum,Finset.mul_sum]
    exact le_of_eq (sum_congr rfl fun z _ => by unfold U;ring)

end Gas

end Kondo
