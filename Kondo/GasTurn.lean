module

public import Kondo.GasSym

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Polymer

open Kondo.Flow

variable {V : Type} [Fintype V] {M P D Y : Op V} {a b t : ℝ}

def turn (Y : Op V) (s : ℝ) := exp (((1-s)*(1/2)) • Y)

def drive (Y : Op V) (k : ℝ) (F : ℝ → Op V) (s : ℝ) :=
  Real.exp (s^2*k) • (turn Y s * F s * turn Y s)

theorem turn_sym (hY : Yᵀ = Y) (t : ℝ) : (turn Y t)ᵀ = turn Y t := by
  rw [turn,← Matrix.exp_transpose,transpose_smul,hY]

theorem turn_deriv (Y : Op V) (s : ℝ) :
    HasDerivAt (turn Y) ((-(1/2):ℝ) • (turn Y s * Y)) s ∧
    HasDerivAt (turn Y) ((-(1/2):ℝ) • (Y * turn Y s)) s := by
  have h := ((hasDerivAt_id' s).const_sub 1).mul_const (1/2)
  rw [neg_mul,one_mul] at h
  exact ⟨(hasDerivAt_exp_smul_const Y _).scomp s h,
    (hasDerivAt_exp_smul_const' Y _).scomp s h⟩

theorem drive_deriv {F : ℝ → Op V} (Y : Op V) (k s : ℝ) (h : HasDerivAt F D s) :
    HasDerivAt (drive Y k F)
      (Real.exp (s^2*k) • (turn Y s * ((2*s*k) • F s + tangent Y (F s) D) * turn Y s)) s := by
  obtain ⟨hl,hr⟩ := turn_deriv Y s
  have ha := ((hasDerivAt_pow 2 s).mul_const k).exp
  have hh := ha.smul ((hl.mul h).mul hr)
  simp only [Nat.cast_ofNat,Nat.reduceSub,pow_one] at hh
  convert! hh using 1
  simp only [Pi.mul_apply,tangent_eq,add_mul,mul_add,mul_sub,sub_mul,smul_mul_assoc,mul_smul_comm,mul_assoc]
  module

theorem drive_zero {F : ℝ → Op V} (Y : Op V) (k : ℝ) (h : F 0 = 1) :
    drive Y k F 0 = exp Y := by
  simp only [drive,turn,h,zero_pow (by decide : (2:ℕ) ≠ 0),zero_mul,
    Real.exp_zero,one_smul,mul_one]
  rw [← Matrix.exp_add_of_commute _ _ (Commute.refl _),← add_smul]
  norm_num

theorem drive_one (Y : Op V) (k : ℝ) (F : ℝ → Op V) :
    drive Y k F 1 = Real.exp k • F 1 := by simp [drive,turn]

end Polymer

end Kondo
