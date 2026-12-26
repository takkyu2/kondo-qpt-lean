module

public import Kondo.MomentLaw

@[expose] public section

noncomputable section

open Classical Matrix Finset
open scoped Matrix

namespace Kondo

open Kondo.Flow

variable {V : Type} [Fintype V] {o : V → ℕ} {J K : V → V → ℝ} {η : V → ℝ}
  {A B : Op V} {g u a b : ℝ}

def dirichlet (A : Op V) (ω : Op V →ₗ[ℝ] ℝ) (X : Op V) :=
  ω (comm X (comm A X)) / ((2:ℕ):ℝ)

theorem transverse : singlet - tripZero =
    (-2:ℝ) • (exchange - elZ * locZ) := by
  rw [exchange,add_sub_cancel_left]
  simp +decide [raising,raiseS,singlet,tripZero,mul_add,add_mul,transpose_add,E_mul]
  module

variable {ω : Op V →ₗ[ℝ] ℝ}

theorem Isotropic.local_energy (h : Isotropic ω) (i : V) :
    ω (atSite i exchange) = 3 * crossed ω i i := by
  have h1 := h (atSite i (elZ * raiseSᵀ))
  have h2 := h (atSite i (raiseCᵀ * locZ))
  rw [total_local,comm_right,Fold.raise_el,z_plus,neg_mul,mul_smul_comm,lift_add,lift_neg,
    lift_smul,map_add,map_neg,map_smul,smul_eq_mul] at h1
  rw [total_local,comm_right,Fold.el_plus,Fold.raise_z,mul_neg,smul_mul_assoc,lift_add,
    lift_neg,lift_smul,map_add,map_neg,map_smul,smul_eq_mul] at h2
  rw [exchange,lift_add,lift_smul,lift_add,map_add,map_smul,map_add,smul_eq_mul,
    crossed,← lift_mul]
  linarith

theorem Isotropic.f_sum (h : Isotropic ω) (o : V → ℕ) (J : V → V → ℝ)
    (g u : ℝ) (f : V → ℝ) :
    dirichlet (H o J g u) ω (M f) = ∑ i, g * (f i)^2 * (-crossed ω i i) := by
  rw [dirichlet,Kondo.f_sum,map_sum,Finset.sum_div]
  apply sum_congr rfl
  intro i _
  rw [map_smul,smul_eq_mul,P,← lift_sub,transverse,lift_smul,map_smul,smul_eq_mul,
    lift_sub,map_sub,h.local_energy,crossed,lift_mul]
  ring

end Kondo
