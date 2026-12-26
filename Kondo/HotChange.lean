module

public import Kondo.HotBoth
public import Kondo.HotRayMean

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Hot

open Kondo.Flow

variable {V : Type} [Fintype V] {o : V → ℕ} {J : V → V → ℝ} {η : V → ℝ}
  {A X Y B : Op V} {ω : Op V →ₗ[ℝ] ℝ} {g u T h s r : ℝ} {m n : ℕ}
  {S R : Finset V} {i j : V}

open Slab Pulse

def effect (o : V → ℕ) (J : V → V → ℝ) (η : V → ℝ) (g u T h : ℝ) :=
  gap (H o J g u) (bias η h) T

def piece (A X Y : Op V) (T : ℝ) (n : ℕ) :=
  gibbs A T false (ray A X (1/T) n * Y)

theorem Region.compare (l : Region o J η g u T h) {b d : ℝ} {p : Bool}
    (hw : Bound o (effect o J η g u T h) d)
    (hy : GradedOn o S p Y) (hb : Cap Y b) (hx : Confined o {i} X)
    (hp : GradedOn o {i} p X) (ha : Cap X 1) (n : ℕ) :
    |piece (H o J g u+bias η h) X Y T n - piece (H o J g u) X Y T n| ≤
      (2*d*2^S.card*b + h*b) * (1/8)^n := by
  have he := ray_mean l.toMild hw hy hb hx hp ha l.high n
  have ht := ((difference l.toMild.cost l.color l.inj l.pos l.smallField
    hx ha l.high n).mul hb).mean l.state
  rw [sub_mul,map_sub,mul_right_comm h] at ht
  simp only [effect,gap,LinearMap.sub_apply] at he
  rw [piece,piece,add_mul,add_comm (_*(1/8:ℝ)^n) (h*b*_)]
  exact (abs_sub_le _ (gibbs (H o J g u+bias η h) T false (ray (H o J g u) X (1/T) n * Y)) _).trans (add_le_add ht he)

theorem Region.exchange (l : Region o J η g u T h) {b d : ℝ} {p : Bool}
    (hw : Bound o (effect o J η g u T h) d)
    (hy : GradedOn o S p Y) (hb : Cap Y b) (hx : Confined o {i} X)
    (hp : GradedOn o {i} p X) (ha : Cap X 1) :
    |effect o J η g u T h (Y*X) - effect o J η g u T h (X*Y)| ≤
      (2*d*2^S.card*b + h*b) / 7 := by
  have hh := (thermal_sum l.costBoth l.symm l.high hx ha Y).sub
    (thermal_sum (l.toMild.cost.mono (by norm_num : (13:ℝ) ≤ 14))
      (H_trans _ _ _ _ l.sym) l.high hx ha Y)
  have he := tail_bound hh (l.compare hw hy hb hx hp ha)
  simpa [effect,gap,ray,nest] using he

end Hot

end Kondo
