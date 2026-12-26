module

public import Kondo.BridgeReturn
public import Kondo.CenterConditions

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

def bill (a b r : ℝ) := 12*2^30/8 * (1/2^14 * (b*r^2) + b*(3*a) + 40960*a^2)

theorem Ladder.price (d : Ladder c Q B) (hs : SmallRows c u) (hb : 0 ≤ b) (r : ℝ) (x y : X) :
    |u| * (∑ z, c.H x z * (12*2^30*
      (b*r^2 + b*(d.paths z).single y + (d.paths z).both y))) ≤ bill (c.j*B) b r := by
  have hh (z : X) := (d.paths z).sn y
  have hg (z : X) := (d.paths z).bn y
  have he : (∑ z, c.H x z * (12*2^30*
      (b*r^2 + b*(d.paths z).single y + (d.paths z).both y))) =
      12*2^30*((∑ z, c.H x z) * (b*r^2) + b*(∑ z, c.H x z*(d.paths z).single y) +
        ∑ z, c.H x z*(d.paths z).both y) := by
    simp only [Finset.mul_sum,Finset.sum_mul,← sum_add_distrib]
    exact sum_congr rfl fun _ _ => by ring
  refine (mul_le_mul_of_nonneg_right hs.scale (sum_nonneg fun z _ =>
    mul_nonneg (d.hp x z) (by have h₁ := hh z; have h₂ := hg z; positivity))).trans ?_
  rw [he,bill]
  linarith only [mul_le_mul_of_nonneg_right (hs.row x) (mul_nonneg hb (sq_nonneg r)),
    mul_le_mul_of_nonneg_left (d.cross x y) (mul_nonneg hb d.jp),d.split x y]

theorem Ladder.budget (d : Ladder c Q B) (hs : SmallRows c u)
    (hr : r^2 ≤ b) (hb : c.j*B ≤ b)
    (hp : (1/8* (1/2^14)) * (2^30*b) ≤ min r c.δ / 128)
    (hl : (1/8) * (2^30*b) ≤ 24*c.δ) (hc : bill (c.j*B) b r ≤ r^2/128) :
    Budget c d.paths r u b := by
  have h0 := (sq_nonneg _).trans hr
  refine ⟨hs,hr,d.reaches,?_,?_,?_,fun x y => (d.price hs h0 r x y).trans hc⟩
  · intro x y
    linarith only [mul_le_mul_of_nonneg_left (d.cross' x y) d.jp,hb]
  · intro x
    have he : |u| * (∑ y, c.H x y) ≤ 1/8*(1/2^14) := by
      linarith only [hs.row x,mul_le_mul_of_nonneg_right hs.scale
        (sum_nonneg (s := univ) fun y _ => d.hp x y)]
    exact (mul_le_mul_of_nonneg_right he (by positivity)).trans hp
  linarith only [mul_le_mul_of_nonneg_right hs.scale h0,mul_le_mul_of_nonneg_left hl d.jp]

end Gas.Hub

end Kondo
