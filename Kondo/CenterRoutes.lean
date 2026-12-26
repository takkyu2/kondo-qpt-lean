module

public import Kondo.CenterShift
public import Kondo.HubReady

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
  {z : X}

/-- Two resolvent inequalities for a fixed reference site. -/
structure Reaches (c : Rates X V) (p : Routes X) (z : X) : Prop where
  first : ∀ x, c.H x z + 4096*c.j * (∑ y, c.H x y * p.single y) ≤ p.single x
  second : ∀ x, 4096*c.j * (∑ y, c.H x y * (p.both y + p.single y^2)) ≤ p.both x

structure SmallRows (c : Rates X V) (u : ℝ) : Prop where
  row : ∀ x, c.j * (∑ y, c.H x y) ≤ 1/2^14
  scale : |u| ≤ c.j/8

theorem Reaches.pay (h : Reaches c p z) (hc : Stable c π r) (d : Tariff r)
    (A : List (Field X)) (x : X) :
    c.H x z*d.slope p A + 300*c.j*(∑ y, c.H x y*d.bump p A y) ≤ d.gain p A x := by
  have hj := hc.jp
  have h₁ := (d.gain₀ p A x).1
  have h₂ := d.t0
  have he : (∑ y, c.H x y*d.bump p A y) ≤
      3*d.slope p A*(∑ y, c.H x y * p.single y) +
      6*d.two*(∑ y, c.H x y * (p.both y + p.single y^2)) := by
    rw [Finset.mul_sum,Finset.mul_sum,← sum_add_distrib]
    refine sum_le_sum fun y _ => ?_
    unfold Tariff.bump Tariff.gain
    linarith only [mul_nonneg (hc.H0 x y) (mul_nonneg h₂ (p.bn y))]
  have hq := sum_nonneg (s := univ) fun y _ => mul_nonneg (hc.H0 x y) (p.sn y)
  have hp := sum_nonneg (s := univ) fun y _ => mul_nonneg (hc.H0 x y)
    (add_nonneg (p.bn y) (sq_nonneg (p.single y)))
  unfold Tariff.gain
  linarith only [mul_le_mul_of_nonneg_left he hj,
    mul_le_mul_of_nonneg_right (h.first x) h₁,mul_le_mul_of_nonneg_right (h.second x) h₂,
    mul_nonneg (mul_nonneg hj hq) h₁,mul_nonneg (mul_nonneg hj hp) h₂]

theorem Reaches.total (h : Reaches c p z) (hc : Stable c π r) (hs : SmallRows c u)
    (d : Tariff r) (W A : List (Field X)) (x : X) (o t : Bool) (e : ℝ) (hm : 0 ≤ M) :
    c.H x z*d.slope p A + (M+d.atWord p e W A) +
      300*c.j*(∑ y, c.H x y*(M+d.atWord p e W A+d.bump p A y)) ≤
    (M/2+d.atWord p e W ((o,x,t)::A))*8 := by
  rw [d.inc]
  simp only [mul_add (c.H x _) (M+_),sum_add_distrib,← Finset.sum_mul]
  have ha := d.nn p e W A
  have hb := mul_le_mul_of_nonneg_right (hs.row x) (add_nonneg hm ha)
  linarith only [hb,h.pay hc d A x,(d.gain₀ p A x).2,ha,hm]

theorem SmallRows.interaction (h : SmallRows c u) (hh : ∀ x y, 0 ≤ c.H x y) (x : X) :
    2000*|u| *(∑ y, c.H x y) ≤ 1/8 := by
  linarith only [h.row x,mul_le_mul_of_nonneg_right h.scale
    (sum_nonneg (s := univ) fun y _ => hh x y)]

end Gas.Hub

end Kondo
