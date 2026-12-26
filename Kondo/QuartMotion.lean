module

public import Kondo.QuartAtom
public import Kondo.TablePiece

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Gas.Hub

open Kondo.Flow

open Kondo.Wick Kondo.Gas

variable {X V : Type} [Fintype V] {π : X → V} {τ : X → ℝ}
  {o : V → ℕ} {J : V → V → ℝ} {T : ℝ} {z : List X} {W : List (Field X)} {x : X}
  {E : Levels (oneBody J)} {L : X → X → ℝ}
variable {G : X → Dir → ℝ} {φ : X → ℝ} {U : V → Mono} {u : ℝ}

open Growth

def onsite (u : ℝ) (i : V) :=
  1 + (u/2) • (1-Q i) + (u/2)^2 • (occ i false * occ i true)

def factor (η : V → ℝ) (g u h dt : ℝ) (i : V) :=
  onsite (dt*u) i + ((dt*h*η i) • (onsite (dt*u) i * atSite i locZ) +
      (-(dt*g)) • atSite i exchange)

variable (o : V → ℕ) (J : V → V → ℝ) (π : X → V) (τ : X → ℝ)
  (η : V → ℝ) (g u h dt : ℝ) (x : X)

theorem poly_motion (ho : Function.Injective o) :
    sitePoly o J π τ u x = Slab.motion (kinetic o J) (onsite u (π x)) (τ x) := by
  rw [sitePoly,eval_count,eval_count,eval_four _ _ _ _ _ ho,onsite,← double_occ]
  simp only [sub_eq_add_neg,← neg_smul,motion_add,motion_scale,motion_one]
  unfold coeff
  module

theorem row_motion (ho : Function.Injective o) :
    rowFactor o J π τ (exchangeAmp X g dt) (fieldAmp π η h dt) (dt*u) x =
    Slab.motion (kinetic o J) (factor η g u h dt (π x)) (τ x) := by
  have hs : Slab.motion (kinetic o J) (atSite (π x) (pauli (spinTag none))) (τ x) =
      atSite (π x) (pauli (spinTag none)) := fixed_spin _ _ _ _ _
  have hz : pauli (spinTag none) = (2:ℝ) • locZ := switch_z
  rw [hz,lift_smul,motion_scale] at hs
  rw [rowFactor,exchange_motion,poly_motion _ _ _ _ _ _ ho,hz,lift_smul,← hs,fieldAmp,
    factor,motion_add,motion_add,motion_scale,motion_scale,motion_mul,mul_smul_comm]
  module

end Gas.Hub

end Kondo
