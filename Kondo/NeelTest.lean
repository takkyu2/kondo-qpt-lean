module

public import Kondo.SpinWard
public import Kondo.ProductZ

@[expose] public section

noncomputable section

open Classical Matrix Finset
open scoped Matrix

namespace Kondo

open Kondo.Flow

variable {V : Type} [Fintype V] {o : V → ℕ} {J K : V → V → ℝ} {η : V → ℝ}
  {A B : Op V} {g u a b : ℝ}

def offMass (K : V → V → ℝ) := ∑ i, ∑ j, if i = j then 0 else K j i

def offMoment (K : V → V → ℝ) (η : V → ℝ) (ω : Op V →ₗ[ℝ] ℝ) :=
  ∑ i, ∑ j, if i = j then 0 else K j i * (η i * η j * zz ω i j)

variable {ω : Op V →ₗ[ℝ] ℝ}

theorem spin_trial (hp : ∀ i, η i * η i = 1) (K : V → V → ℝ)
    (hw : State ω) (hs : Isotropic ω) :
    ω (rkky K η) - diagonalState (poles η) (rkky K η) =
      offMass K / 8 - (3/2) * offMoment K η ω := by
  simp only [rkky,map_sum,offMass,offMoment,Finset.sum_div,Finset.mul_sum,← sum_sub_distrib]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  rw [map_smul,map_smul,smul_eq_mul,smul_eq_mul]
  by_cases h : i = j
  · subst j
    rw [spinPair_self,map_smul,map_smul,hw.1,(diagonal_state _).1]
    simp
  rw [ite_eq_right h,ite_eq_right h,polar_test hp h,hs.pair,pairWeight,Nat.cast_ofNat]
  have h1 := hp i
  have h2 := hp j
  linear_combination (K j i * η j^2 / 8) * h1 + (K j i / 8) * h2

theorem trial_lower (hp : ∀ i, η i * η i = 1) (K : V → V → ℝ)
    (hw : State ω) (hs : Isotropic ω) :
    offMass K / 12 - (2/3)*(ω (rkky K η) - minEnergy (rkky K η)) ≤
      offMoment K η ω := by
  linarith [spin_trial hp K hw hs,minEnergy_le (rkky K η) (diagonal_state (poles η))]

theorem ground_rotation (ho : Function.Injective o) (hj : ∀ i j, J i j = J j i)
    (hp : bipartite J η) (hc : ∀ i j, Relation.ReflTransGen (fun a b => J a b ≠ 0) i j)
    (hg : 0 < g) (hu : 0 ≤ u) (hw : Ground (H o J g u) ω) : Isotropic ω := by
  obtain ⟨L⟩ := Levels.exists_of_symm (H_trans o J g u hj)
  rw [← L.at_zero (bipartite_finite o J η g u ho hj hp hc hg hu) hw]
  exact L.central 0 (plus_H _ _ _ _)

end Kondo
