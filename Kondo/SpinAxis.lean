module

public import Kondo.SpinPair

@[expose] public section

noncomputable section

open Classical Matrix Finset
open scoped Matrix

namespace Kondo

open Kondo.Flow

variable {V : Type} [Fintype V] {o : V → ℕ} {J K : V → V → ℝ} {η : V → ℝ}
  {A B : Op V} {g u a b : ℝ}

theorem spinPair_eta (η : V → ℝ) (i j : V) :
    comm (weighted η pairUp) (spinPair i j) = 0 := by
  apply spinPair_idle
  intro k
  have hz : comm pairUp locZ = 0 := by
    rw [comm,z_diag]
    simp +decide [pairUp,mul_add,add_mul,mul_sub,sub_mul,E_mul]
    module
  have hu : comm pairUp raiseS = 0 := by
    simp +decide [comm,pairUp,raiseS,mul_add,add_mul,E_mul]
  have hd : comm pairUp raiseSᵀ = 0 := by
    simp +decide [comm,pairUp,raiseS,transpose_add,mul_add,add_mul,E_mul]
  simp [weighted_local,hz,hu,hd]

theorem plus_up : comm plus raiseS = 0 := by
  simp +decide [comm,plus,raising,raiseS,mul_add,add_mul,E_mul]

theorem spinPair_plus (i j : V) : comm (total V plus) (spinPair i j) = 0 := by
  rw [spinPair,Nat.cast_ofNat,comm_addR,comm_smulR,comm_addR]
  simp only [comm_right,total_local,Fold.raise_z,plus_up,z_plus,lift_neg,
    lift_smul,lift_zero,mul_smul_comm,smul_mul_assoc,mul_zero,zero_mul,neg_mul,
    mul_neg,add_zero,zero_add]
  module

theorem Levels.spin_isotropic (L : Levels A) (T : ℝ) (hs : total V plus * A = A * total V plus)
    (i j : V) : L.equilibrium T (spinPair i j) = 3 * zz (L.equilibrium T) i j := by
  have h1 := L.central T hs (atSite i locZ * atSite j raiseSᵀ)
  have h2 := L.central T hs (atSite i raiseSᵀ * atSite j locZ)
  rw [comm_right,total_local,total_local,Fold.raise_z,z_plus,lift_neg,lift_smul,neg_mul,
    mul_smul_comm,map_add,map_neg,map_smul,smul_eq_mul] at h1
  rw [comm_right,total_local,total_local,Fold.raise_z,z_plus,lift_neg,lift_smul,mul_neg,
    smul_mul_assoc,map_add,map_neg,map_smul,smul_eq_mul] at h2
  rw [spinPair,Nat.cast_ofNat,zz,map_add,map_smul,map_add,smul_eq_mul]
  linarith

end Kondo
