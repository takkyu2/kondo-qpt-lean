module

public import Kondo.TableExchange
public import Kondo.LegInput

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Gas

open Kondo.Flow

variable {X V : Type} [Fintype V] {π : X → V} {τ : X → ℝ}
  {o : V → ℕ} {J : V → V → ℝ} {T : ℝ} {z : List X} {W : List (Field X)} {x : X}
  {E : Levels (oneBody J)} {L : X → X → ℝ}

open Growth

def exchangeAmp (X : Type) (g dt : ℝ) : X → Dir → ℝ := fun _ a =>
  (-(dt*g)/4) * cross (axis a) (axis a)

def fieldAmp (π : X → V) (η : V → ℝ) (h dt : ℝ) (x : X) := dt*h*η (π x)/2

def localHeat (η : V → ℝ) (g h : ℝ) (i : V) :=
  g • atSite i exchange - (h*η i) • atSite i locZ

variable (o : V → ℕ) (J : V → V → ℝ) (π : X → V) (τ : X → ℝ)
  (η : V → ℝ) (g h dt : ℝ) (x : X)

theorem vertex_motion (a : Dir) (b : Bool) :
    vertexMat o J π τ x a b =
    Slab.motion (kinetic o J) (atSite (π x) (localPair a b)) (τ x) := by
  simp only [vertexMat,evalWord,Wick.product,legPair,List.map_cons,List.map_nil,
    List.prod_cons,List.prod_nil,mul_one,stamp,Wick.timed,Wick.orient,Bool.false_eq_true,↓reduceIte]
  rw [localPair,lift_mul,← lift_pair o,motion_mul,motion_mul,fixed_spin]

theorem exchange_motion :
    (∑ a, exchangeAmp X g dt x a • ∑ b, sg (axis a) b • vertexMat o J π τ x a b) =
    (-(dt*g)) • Slab.motion (kinetic o J) (atSite (π x) exchange) (τ x) := by
  have he := congrArg (fun A => Slab.motion (kinetic o J) (atSite (π x) A) (τ x))
    exchange_pauli
  simp only [lift_sum,lift_smul,motion_scale,motion_sum] at he
  simp only [exchangeAmp,vertex_motion,mul_smul,← Finset.smul_sum]
  rw [he,smul_smul]
  congr 1
  ring

theorem motion_add (A B C : Op V) (t : ℝ) :
    Slab.motion A (B+C) t = Slab.motion A B t + Slab.motion A C t := by
  simp [Slab.motion,add_mul,mul_add]

theorem motion_one (A : Op V) (t : ℝ) : Slab.motion A 1 t = 1 := by
  rw [Slab.motion,mul_one,neg_smul,exp_cancel']

theorem factor_motion :
    factorMat o J π τ (exchangeAmp X g dt) (fieldAmp π η h dt) x =
    Slab.motion (kinetic o J) (1 + (-dt) • localHeat η g h (π x)) (τ x) := by
  have hs : Slab.motion (kinetic o J) (atSite (π x) (pauli (spinTag none))) (τ x) =
      atSite (π x) (pauli (spinTag none)) := fixed_spin _ _ _ _ _
  have hz : pauli (spinTag none) = (2:ℝ) • locZ := switch_z
  rw [hz,lift_smul,motion_scale] at hs
  rw [factorMat,exchange_motion,hz,lift_smul,← hs,fieldAmp,motion_add,motion_one,localHeat,
    sub_eq_add_neg,← neg_smul,motion_scale,motion_add,motion_scale,motion_scale]
  module

end Gas

end Kondo
