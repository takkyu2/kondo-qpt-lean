module

public import Kondo.QuartMotion

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Gas.Hub

open Kondo.Flow

open Kondo.Wick Kondo.Gas

variable {V : Type} [Fintype V] {o : V → ℕ} {J : V → V → ℝ}
  {A B : Op V} {T : ℝ}
variable {η : V → ℝ} {g u h dt : ℝ} {n : ℕ} {E : Levels (oneBody J)}
  {L : Slot V n → Slot V n → ℝ}

variable (o : V → ℕ) (J : V → V → ℝ) (η : V → ℝ) (g u h dt : ℝ)

def tangent (η : V → ℝ) (g u h : ℝ) (i : V) :=
  (u/2) • (1-Q i) + ((h*η i) • atSite i locZ + (-g) • atSite i exchange)

def piece (η : V → ℝ) (g u h dt : ℝ) :=
  backwards (factor η g u h dt) (siteList V)

def matrixProduct (o : V → ℕ) (J : V → V → ℝ) (η : V → ℝ) (g u h dt : ℝ) (n : ℕ) :=
  (exp ((-dt) • kinetic o J) * piece η g u h dt)^n

theorem product_factors (ho : Function.Injective o) (n : ℕ) :
    backwards (rowFactor o J Prod.snd (clock dt) (exchangeAmp (Slot V n) g dt)
      (fieldAmp Prod.snd η h dt) (dt*u)) (ticks V n) =
      sequenceMat (kinetic o J) (piece η g u h dt) dt n := by
  rw [ticks,backwards_flat,sequenceMat]
  refine congrArg (fun D => backwards D (List.finRange n)) ?_
  funext k
  rw [backwards_map,piece,← backwards_motion]
  refine congrArg (fun D => backwards D (siteList V)) ?_
  funext i
  exact row_motion o J Prod.snd (clock dt) η g u h dt (k,i) ho

theorem tangent_sum :
    -kinetic o J + (∑ i, tangent η g u h i) =
      ((Fintype.card V:ℝ) * (u/2)) • (1:Op V) - (H o J g u - h • M η) := by
  simp only [tangent,H,M,Q,lift_add,lift_smul,smul_sub,sum_add_distrib,sum_sub_distrib,
    Finset.smul_sum,smul_smul,sum_const,card_univ,← Nat.cast_smul_eq_nsmul ℝ]
  simp only [neg_smul,sum_neg_distrib]
  abel

end Gas.Hub

end Kondo
