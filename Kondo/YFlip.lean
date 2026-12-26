module

public import Kondo.BoxAction
public import Kondo.SpinPair

@[expose] public section

noncomputable section

open Classical Matrix Finset
open scoped Matrix

namespace Kondo

namespace Mirror

variable {V W : Type} [Fintype V] [Fintype W] {l r : W → V}
  (h : Function.Bijective (Sum.elim l r))

def Y : Atom := raiseS - raiseSᵀ

def skew (A : Atom) := Aᵀ * Y = Y * (-A)

theorem skew_raise : skew raiseS := by
  simp +decide [skew,Y,raiseS,mul_sub,sub_mul,transpose_add,mul_add,add_mul,E_mul]
  abel

theorem skew_lower : skew raiseSᵀ := by
  simp +decide [skew,Y,raiseS,mul_sub,sub_mul,transpose_add,mul_add,add_mul,E_mul]

theorem skew_z : skew locZ := by
  unfold skew
  rw [z_trans,z_diag]
  simp +decide [Y,raiseS,transpose_add,mul_neg,add_mul,mul_add,
    mul_sub,sub_mul,E_mul]
  module

theorem Y_inv : Y * Yᵀ = 1 ∧ Yᵀ * Y = 1 := by
  have hi : raiseS * raiseS = 0 := by simp +decide [raiseS,add_mul,mul_add,E_mul]
  have hj : raiseSᵀ * raiseSᵀ = 0 := by rw [← transpose_mul,hi,transpose_zero]
  simp only [Y,transpose_sub,transpose_transpose,sub_mul,mul_sub,hi,hj,sub_zero,
    zero_sub,sub_neg_eq_add]
  exact ⟨car_spin,(add_comm _ _).trans car_spin⟩

def Yall (W : Type) [Fintype W] := tensorOp (fun _ : W => Y)

theorem Yall_inv : Yall W * (Yall W)ᵀ = 1 ∧ (Yall W)ᵀ * Yall W = 1 := by
  simp only [Yall,tensorOp_trans,tensorOp_mul,Y_inv.1,Y_inv.2,tensorOp_one,and_self]

theorem flip_site {A : Atom} (ha : skew A) (i : W) :
    (atSite i A)ᵀ * Yall W = Yall W * (-atSite i A) := by
  have ht : atSite i (-A) = -atSite i A := by
    simp
  rw [lift_transpose,← ht, Yall,local_tensor,tensor_local,show Aᵀ * Y = _ from ha]

end Mirror

end Kondo
