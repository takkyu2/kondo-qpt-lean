module

public import Kondo.WickFrame
public import Kondo.TagCAR
public import Kondo.Geometry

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

open Fold

variable {f g : V → ℝ}

def field (f : V → ℝ) (p : Bool) : Mat V :=
  ∑ i, f i • mode (ordering V) i p

theorem field_tr (f : V → ℝ) (p : Bool) : (field f p)ᵀ = field f (!p) := by
  simp only [field,Matrix.transpose_sum,transpose_smul,mode_trans]

theorem field_odd (f : V → ℝ) (p : Bool) :
    field f p * stripe V = -(stripe V * field f p) := by
  simp only [field,Finset.sum_mul,Finset.mul_sum,smul_mul_assoc,mul_smul_comm,
    Pulse.odd,smul_neg,sum_neg_distrib]

theorem field_same (f g : V → ℝ) :
    field f false * field g false = -(field g false * field f false) := by
  rw [field,field,Finset.sum_mul,Finset.mul_sum,← sum_neg_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum,Finset.sum_mul,← sum_neg_distrib]
  refine sum_congr rfl fun j _ => ?_
  rw [smul_mul_assoc,mul_smul_comm,mul_smul_comm,smul_mul_assoc]
  by_cases h : i = j
  · subst j; simp [Pulse.nil_mode]
  rw [mode_opp (ordering_injective V) h,smul_neg,smul_neg]

theorem field_both (f g : V → ℝ) :
    field f false * field g true + field g true * field f false = (f ⬝ᵥ g) • (1 : Mat V) := by
  rw [field,field,Finset.sum_mul,Finset.mul_sum,← Finset.sum_add_distrib,dotProduct,
    Finset.sum_smul]
  refine sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum,Finset.sum_mul,← Finset.sum_add_distrib,sum_eq_single i]
  · rw [smul_mul_assoc,mul_smul_comm,mul_smul_comm,smul_mul_assoc,
      ← smul_add,← smul_add,mode_vac,mode_occ,sub_add_cancel,smul_smul]
  · intro j _ h
    rw [smul_mul_assoc,mul_smul_comm,mul_smul_comm,smul_mul_assoc,← smul_add,
      ← smul_add,mode_opp (ordering_injective V) (Ne.symm h),neg_add_cancel,smul_zero,smul_zero]
  simp

end Wick

end Kondo
