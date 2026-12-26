module

public import Kondo.ThermR

@[expose] public section

noncomputable section

open Classical Matrix Finset
open MeasureTheory Filter Topology
open scoped Matrix ComplexConjugate ComplexOrder

namespace Kondo

variable {V : Type} [Fintype V] {A B : Op V} {η : V → ℝ} {T : ℝ}

def Isotropic (ω : Op V →ₗ[ℝ] ℝ) := ∀ X, ω (comm (total V plus) X) = 0

theorem gibbs_trace (A X : Op V) (T : ℝ) (c : Bool) :
    gibbs A T c X = (selectQ V c * heat A T * selectQ V c * X).trace / partitionQ A T c := by
  change (heat A T * (selectQ V c * X * selectQ V c)).trace / partitionQ A T c = _
  rw [Matrix.trace_mul_cycle',← mul_assoc,← mul_assoc]

theorem thermal_central (T : ℝ) (c : Bool) (ha : B * A = A * B)
    (hq : totalQ V * B = B * totalQ V) (X : Op V) : gibbs A T c (comm B X) = 0 := by
  have h : Commute B (heat A T) := (Commute.smul_right ha (-1/T)).exp_right
  have hp : Commute B (selectQ V c) := (select_comm hq c).symm
  have hh := (hp.mul_right h).mul_right hp
  rw [comm,map_sub,gibbs_trace,gibbs_trace,← mul_assoc,← hh.eq,Matrix.trace_mul_cycle,
    Matrix.trace_mul_comm (X*B),sub_self]

theorem thermal_rotation (o : V → ℕ) (J : V → V → ℝ) (g u T : ℝ) (c : Bool) :
    Isotropic (gibbs (H o J g u) T c) := by
  have h : totalQ V * total V plus = total V plus * totalQ V := by
    symm
    apply comm_eq.mp
    simp only [totalQ,comm_sumR,total_local,plus_Qsite,lift_zero,sum_const_zero]
  exact thermal_central T c (plus_H o J g u) h

theorem Isotropic.pair {ω : Op V →ₗ[ℝ] ℝ} (h : Isotropic ω) (i j : V) :
    ω (spinPair i j) = 3 * zz ω i j := by
  have h1 := h (atSite i locZ * atSite j raiseSᵀ)
  have h2 := h (atSite i raiseSᵀ * atSite j locZ)
  rw [comm_right,total_local,total_local,Fold.raise_z,z_plus,lift_neg,lift_smul,neg_mul,
    mul_smul_comm,map_add,map_neg,map_smul,smul_eq_mul] at h1
  rw [comm_right,total_local,total_local,Fold.raise_z,z_plus,lift_neg,lift_smul,mul_neg,
    smul_mul_assoc,map_add,map_neg,map_smul,smul_eq_mul] at h2
  rw [spinPair,Nat.cast_ofNat,zz,map_add,map_smul,map_add,smul_eq_mul]
  linarith

end Kondo
