module

public import Kondo.WickPush

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Wick

open Kondo.Flow

variable {I V : Type} [Fintype V] {C : I → I → ℝ}
  {b d r a t : ℝ} {x y : I} {A B W : List I} {G : List I → ℝ}

namespace Frame

variable (l : Frame V C b) (F : Family I V)

end Frame

structure Source (I : Type) where
  support : Finset (List I)
  coeff : I → List I → ℝ
  odd : ∀ x w, w ∈ support → coeff x w ≠ 0 → (-1:ℝ)^w.length = -1

namespace Frame

variable (l : Frame V C b) (K : Source I) (F : Family I V)

def correction (l : Frame V C b) (K : Source I) (x : I) : Family I V →ₗ[ℝ] Family I V :=
  ∑ w ∈ K.support, K.coeff x w • l.push w

def transfer (l : Frame V C b) (K : Source I) (x : I) : Family I V →ₗ[ℝ] Family I V :=
  act (l.D x) + act (l.B x) + l.correction K x

theorem correction_apply (x : I) :
    l.correction K x F = ∑ w ∈ K.support, K.coeff x w • l.push w F := by
  simp only [correction,LinearMap.sum_apply,LinearMap.smul_apply]

theorem transfer_apply (x : I) :
    l.transfer K x F = act (l.D x) F + act (l.B x) F + l.correction K x F := rfl

theorem lower_correction (x y : I) :
    act (l.D y) (l.correction K x F) = -l.correction K x (act (l.D y) F) := by
  rw [correction_apply,correction_apply,map_sum,← sum_neg_distrib]
  refine sum_congr rfl fun w hw => ?_
  by_cases h : K.coeff x w = 0
  · simp [h]
  rw [map_smul,lower_push,K.odd _ _ hw h,neg_one_smul,smul_neg]

theorem lower_transfer (x y : I) :
    act (l.D y) (l.transfer K x F) = C x y • F - l.transfer K x (act (l.D y) F) := by
  rw [transfer_apply,transfer_apply,map_add,map_add,lower_correction]
  funext w
  simp only [Pi.sub_apply,Pi.neg_apply,Pi.smul_apply,Pi.add_apply,act_apply,Matrix.mulVec_mulVec,
    l.dd y x,l.db y x,Matrix.neg_mulVec,Matrix.sub_mulVec,Matrix.smul_mulVec,one_mulVec]
  abel

end Frame

end Wick

end Kondo
