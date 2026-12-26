module

public import Kondo.WickFrame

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

theorem act_apply (M : Matrix V V ℝ) (A : List I) : act M F A = M *ᵥ F A := rfl

theorem put_apply (x : I) (A : List I) :
    l.put x F A = l.D x *ᵥ F A + l.P *ᵥ F (x::A) := rfl

@[simp] theorem push_nil : l.push [] F = F := rfl

theorem push_cons (x : I) (A : List I) : l.push (x::A) F = l.push A (l.put x F) := rfl

theorem push_join (A B : List I) : l.push (A++B) F = l.push B (l.push A F) := by
  induction A generalizing F with
  | nil => rfl
  | cons x A ih => rw [List.cons_append,push_cons,ih,push_cons]

theorem lower_put (x y : I) :
    act (l.D y) (l.put x F) = -l.put x (act (l.D y) F) := by
  funext w
  simp only [act_apply,put_apply,Pi.neg_apply,Matrix.mulVec_add,Matrix.mulVec_mulVec,
    l.dd y x,l.pd,Matrix.neg_mulVec,neg_add]

theorem lift_put (x y : I) :
    l.put y (act (l.B x) F) = C x y • F - act (l.B x) (l.put y F) := by
  funext w
  simp only [act_apply,put_apply,Pi.sub_apply,Pi.smul_apply,Matrix.mulVec_add,Matrix.mulVec_mulVec,
    l.db y x,l.pb,Matrix.neg_mulVec,Matrix.sub_mulVec,Matrix.smul_mulVec,Matrix.one_mulVec]
  abel

theorem lower_push (y : I) (A : List I) :
    act (l.D y) (l.push A F) = (-1:ℝ)^A.length • l.push A (act (l.D y) F) := by
  induction A generalizing F with
  | nil => simp
  | cons x A ih =>
    rw [push_cons,ih,lower_put,map_neg,push_cons,List.length_cons,pow_succ,mul_neg_one,
      neg_smul,smul_neg]

end Frame

end Wick

end Kondo
