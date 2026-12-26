module

public import Kondo.Deflection
public import Kondo.ProductZ

@[expose] public section

noncomputable section

open Classical Matrix Finset
open scoped Matrix NNReal
open MeasureTheory ProbabilityTheory Real

namespace Kondo

namespace Readout

variable {I : Type} [Fintype I] {V : Type} [Fintype V] {T : Type} [Fintype T]
  {η : V → ℝ} {K : V → V → ℝ}
  {F G : T → V → ℝ} {v : Config V → ℝ} {ω : Op V →ₗ[ℝ] ℝ}

theorem wash_one (a : T → Config V → ℝ) :
    wash a univ (1 : Op V) = 1 := by
  simpa only [diagonal_one] using wash_diag a univ (fun _ => 1)

theorem wash_pair (F : T → V → ℝ) (η : V → ℝ) (i j : V) (hi : Isotropic ω) :
    ω (wash (read F η) univ (spinPair i j)) =
      ω (spinPair i j) - 2*(1-exp (-spread F η i j/8))*zz ω i j := by
  by_cases he : i = j
  · simp [he,spinPair_self,wash_one,spread]
  have hv : wash (read F η) univ (atSite i locZ * atSite j locZ) =
      atSite i locZ * atSite j locZ := by
    rw [diag_z,diag_z,diagonal_mul_diagonal,wash_diag]
  have ht : wash (read F η) univ (atSite i raiseSᵀ * atSite j raiseS) =
      exp (-spread F η i j/8) • (atSite i raiseSᵀ * atSite j raiseS) := by
    have hh : spread F η j i = spread F η i j := by
      exact sum_congr rfl fun _ _ => by rw [← neg_sub,neg_sq]
    rw [disjoint_sites he, pair_up,hh]
  have hz := hi.pair i j
  rw [spinPair,map_add,map_smul,map_add,Nat.cast_ofNat,smul_eq_mul] at hz
  rw [hi.pair,spinPair]
  simp only [map_add,map_smul,smul_eq_mul,pair_up,ht,hv,Nat.cast_ofNat]
  unfold zz at *
  linarith only [hz,congrArg (fun x => exp (-spread F η i j/8)*x) hz]

def damage (F : T → V → ℝ) (K : V → V → ℝ) (η : V → ℝ) (ω : Op V →ₗ[ℝ] ℝ) :=
  ∑ i, ∑ j, K i j * (η i*η j*zz ω i j) * (1-exp (-spread F η i j/((8:ℕ):ℝ)))

theorem energy_change (hk : ∀ i j, K i j = K j i) (hi : Isotropic ω)
    (F : T → V → ℝ) (η : V → ℝ) :
    ω (wash (read F η) univ (rkky K η)) = ω (rkky K η) + damage F K η ω := by
  simp only [rkky,map_sum,map_smul,smul_eq_mul,damage,← sum_add_distrib]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  rw [wash_pair _ _ _ _ hi,pairWeight,hk j i]
  simp only [Nat.cast_ofNat]
  ring

end Readout

end Kondo
