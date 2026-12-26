module

public import Kondo.BridgeScale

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
  {F L : X → X → ℝ} {g u dt β T σ δ a b r h η : ℝ}
  {c : Rates X V} {s : Spins π} {f₀ f : Obs X} {w : BaseResponse J F L}
  {i : V} {z : List X}

/-- One set of scalar bounds for the finite-temperature response. -/
structure Calm (g u T σ δ : ℝ) : Prop where
  pos : 0 < g
  nn : 0 ≤ u
  temp : 0 < T
  scale : 64*8192*g ≤ σ
  width : 8192*σ + 8*(8192*σ) ≤ 1
  floor : 48*g*8192 ≤ δ
  cap : δ ≤ 1
  loop : 576*8192*g^2 ≤ T/32
  low : 432*g*δ*8192 ≤ 2*T
  small : 2*(δ*T/128 + 24*g*(8192*σ+8*(8192*σ))^2) ≤ δ/16*T
  caseU : u = 0 ∨ LinearRegime g u ∧ σ = meshBand g ∧ δ = meshToll g

theorem Calm.spos (d : Calm g u T σ δ) : 0 < σ := by linarith only [d.scale,d.pos]

theorem Calm.dpos (d : Calm g u T σ δ) : 0 < δ := by linarith only [d.floor,d.pos]

theorem Calm.range (d : Calm g u T σ δ) : 0 < δ*T/128 :=
  div_pos (mul_pos d.dpos d.temp) (by norm_num)

theorem calm_pure (hg : 0 < g) (hl : g ≤ 1/2^62) (ht : 2^51*g^2 ≤ T) :
    Calm g 0 T (band 8192 g) (2^30*g) := by
  unfold band
  have hp : 0 < T := lt_of_lt_of_le (by positivity) ht
  refine ⟨hg,le_rfl,hp,by linarith,by linarith,by linarith,by linarith,?_,?_,?_,Or.inl rfl⟩
  · linarith only [ht,sq_nonneg g]
  · linarith only [ht,sq_nonneg g]
  linarith only [mul_le_mul_of_nonneg_left ht hg.le,pow_pos hg 3]

theorem LinearRegime.calm (d : LinearRegime g u) (ht : 2^59*g^2 ≤ T) :
    Calm g u T (meshBand g) (meshToll g) := by
  have hg := d.pos
  have hp : 0 < T := lt_of_lt_of_le (by positivity) ht
  refine ⟨hg,d.nn,hp,?_,d.r1,?_,?_,?_,?_,?_,Or.inr ⟨d,rfl,rfl⟩⟩
  · unfold meshBand
    linarith
  · unfold meshToll
    linarith
  · unfold meshToll
    linarith only [d.cap]
  · linarith only [ht,sq_nonneg g]
  · unfold meshToll
    linarith only [ht,sq_nonneg g]
  unfold meshBand meshToll
  linarith only [mul_le_mul_of_nonneg_left ht hg.le,pow_pos hg 3]

end Gas.Hub

end Kondo
