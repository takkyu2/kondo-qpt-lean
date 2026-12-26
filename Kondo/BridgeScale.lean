module

public import Kondo.BridgeCollision
public import Kondo.CeilParameters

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

def meshBand (g : ℝ) := 2^27*g
def meshWidth (g : ℝ) := 8192*meshBand g
def meshRad (g : ℝ) := meshWidth g + 8*meshWidth g
def meshToll (g : ℝ) := 2^38*g

structure LinearRegime (g u : ℝ) : Prop where
  pos : 0 < g
  cap : g ≤ 1/2^72
  nn : 0 ≤ u
  size : u ≤ g/8

theorem LinearRegime.width (d : LinearRegime g u) : 0 < meshWidth g := by
  have hg := d.pos
  unfold meshWidth meshBand
  positivity

theorem LinearRegime.r1 (d : LinearRegime g u) : meshRad g ≤ 1 := by
  unfold meshRad meshWidth meshBand
  linarith only [d.cap]

theorem LinearRegime.squared (d : LinearRegime g u) : meshRad g ^ 2 ≤ 2^15*g := by
  unfold meshRad meshWidth meshBand
  linarith only [mul_le_mul_of_nonneg_left d.cap d.pos.le,d.pos]

theorem LinearRegime.check (d : LinearRegime g u) :
    bill (8192*g) (2^15*g) (meshRad g) ≤ meshRad g ^ 2/128 := by
  have hh := mul_le_mul_of_nonneg_left d.cap (sq_nonneg g)
  unfold bill meshRad meshWidth meshBand
  linarith only [hh,sq_nonneg g]

theorem LinearRegime.budget (d : LinearRegime g u)
    (hd : Ladder c Q B) (h : SmallRows c (dt*u))
    (he : c.j*B = 8192*g) (ht : c.δ = meshToll g) :
    Budget c hd.paths (meshRad g) (dt*u) (2^15*g) := by
  apply hd.budget h d.squared
  · rw [he]
    linarith only [d.pos]
  · rw [ht,le_div_iff₀ (by norm_num),le_min_iff]
    unfold meshRad meshWidth meshBand meshToll
    constructor <;> linarith only [d.pos]
  · rw [ht,meshToll]
    linarith only [d.pos]
  rw [he]
  exact d.check

end Gas.Hub

end Kondo
