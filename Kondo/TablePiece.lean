module

public import Kondo.TableSequence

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
variable {G : X → Dir → ℝ} {φ : X → ℝ} {U : V → Mono}

variable (o : V → ℕ) (J : V → V → ℝ) (η : V → ℝ) (g h dt : ℝ)

def piece (η : V → ℝ) (g h dt : ℝ) :=
  backwards (fun i => 1 + (-dt) • localHeat η g h i) (siteList V)

def matrixProduct (o : V → ℕ) (J : V → V → ℝ) (η : V → ℝ) (g h dt : ℝ) (n : ℕ) :=
  (exp ((-dt) • kinetic o J) * piece η g h dt)^n

theorem product_factors (n : ℕ) :
    backwards (factorMat o J Prod.snd (clock dt) (exchangeAmp (Slot V n) g dt)
      (fieldAmp Prod.snd η h dt)) (ticks V n) =
      sequenceMat (kinetic o J) (piece η g h dt) dt n := by
  rw [ticks,backwards_flat,sequenceMat]
  refine congrArg (fun D => backwards D (List.finRange n)) ?_
  funext k
  rw [backwards_map,piece,← backwards_motion]
  refine congrArg (fun D => backwards D (siteList V)) ?_
  funext i
  exact factor_motion o J Prod.snd (clock dt) η g h dt (k,i)

theorem local_sum :
    kinetic o J + (∑ i, localHeat η g h i) = H o J g 0 - h • M η := by
  simp only [localHeat,H,M,zero_div,zero_smul,add_zero,lift_smul,
    sum_sub_distrib,Finset.smul_sum,smul_smul]
  exact (add_sub_assoc _ _ _).symm

end Gas

end Kondo
