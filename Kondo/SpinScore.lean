module

public import Kondo.DirGram
public import Kondo.RKKY

@[expose] public section

noncomputable section

open Classical Matrix Finset
open scoped Matrix

namespace Kondo

namespace Mirror

variable {V W : Type} [Fintype V] [Fintype W] {l r : W → V}
  (h : Function.Bijective (Sum.elim l r))

variable {J K : V → V → ℝ} {F G H' : V → Op V} {A B : W → Op W}
  {u v w : Config V → ℝ}

variable {η f a b : V → ℝ} {Z : Atom}

def Xspin := raiseS + raiseSᵀ

theorem skew_X : skew Xspin := by
  have ha : raiseS * Y = Y * (-raiseSᵀ) := by simpa [skew] using skew_lower
  rw [skew,Xspin,transpose_add,transpose_transpose,add_mul,ha,show raiseSᵀ * Y = _ from
    skew_raise,neg_add,mul_add]

theorem skew_Y : skew Y := by
  have ht : Yᵀ = -Y := by rw [Y,transpose_sub,transpose_transpose,neg_sub]
  rw [skew,ht,neg_mul,mul_neg]

def core (K : V → V → ℝ) (η : V → ℝ) : Op V :=
  score K (component η 0 Xspin) + score K (component η 0 Y)

theorem core_copy (hc : Copies h v u w) (hk : RefKernel l r K)
    (he : ∀ i, η (r i) = -η (l i)) :
    2*(v ⬝ᵥ core K η *ᵥ v) ≤ u ⬝ᵥ core K η *ᵥ u + w ⬝ᵥ core K η *ᵥ w := by
  have hz : duplicate l r (0 : V → ℝ) 0 0 := by simp [duplicate]
  have hx := component_copy h hc hk he hz skew_X (Or.inl (by simp [Xspin,add_comm]))
  have hy := component_copy h hc hk he hz skew_Y (Or.inr ⟨by simp [Y,neg_sub],rfl⟩)
  simp only [core,add_mulVec,dotProduct_add]
  linarith only [hx,hy]

theorem unshifted (hk : ∀ i j, K i j = K j i) (η : V → ℝ) :
    rkky K η = (-1/2:ℝ) • score K (component η 0 locZ) + (-1/8:ℝ) • core K η := by
  unfold rkky score core
  simp only [score,← sum_add_distrib,Finset.smul_sum]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  simp only [component,Pi.zero_apply,zero_smul,sub_zero,transpose_smul,
    pairWeight,hk j i,spinPair,Nat.cast_ofNat,Xspin,Y,lift_add,lift_sub,transpose_add,
    transpose_sub,lift_transpose,transpose_transpose,z_trans,smul_mul_assoc,mul_smul_comm,
    mul_add,add_mul,mul_sub,sub_mul]
  module

end Mirror

end Kondo
