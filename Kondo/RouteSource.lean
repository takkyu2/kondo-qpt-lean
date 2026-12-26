module

public import Kondo.RouteLoc

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Routes

open DOS Real
open scoped ComplexConjugate

variable {m n l i j r : ℕ} {s d g q : ℝ}

variable {z : Z}

theorem loc_eq (hz : Inside m z) : loc m 0 z = 0 ↔ z = 0 := by
  rw [loc,add_zero,cast_zero_iff (by
    intro a
    have he := abs_le.mp (hz a)
    rw [Pi.add_apply,abs_lt]
    omega)]
  refine ⟨fun h => ?_,fun h => by rw [h,zero_add]⟩
  funext a
  have := congrFun h a
  simp only [Pi.add_apply,Pi.zero_apply] at this ⊢
  omega

theorem loc_odd (hz : Inside m z) (a b : Axis) (u : Bool) :
    loc m (E a) z = delta (b,u) ↔ b=a ∧ (if u then z = 0 else z+E a = 0) := by
  let v := if u then E b else -E b
  have hv : castZ m v = delta (b,u) := by
    ext i
    cases u <;> by_cases hi : i=b <;> simp [castZ,v,delta,E,hi]
  have h₁ (c i : Axis) : -1 ≤ E c i ∧ E c i ≤ 1 := by
    by_cases he : i=c <;> simp [he]
  have h₂ (i : Axis) : -1 ≤ v i ∧ v i ≤ 1 := by
    have := h₁ b i
    cases u <;> simp only [v,↓reduceIte,Bool.false_eq_true,Pi.neg_apply] <;> omega
  rw [← hv,loc,← sub_eq_zero,← cast_sub,cast_zero_iff (by
    intro i
    have := abs_le.mp (hz i)
    have := h₁ a i
    have := h₂ i
    rw [Pi.sub_apply,Pi.add_apply,Pi.add_apply,abs_lt]
    omega),sub_eq_zero]
  constructor
  · intro h
    have he : b=a := by
      by_contra hc
      have ht := congrFun h a
      cases u <;> simp only [v,↓reduceIte,Bool.false_eq_true,Pi.neg_apply,Pi.add_apply,
        E_eq,E_ne (Ne.symm hc)] at ht <;> omega
    subst b
    refine ⟨rfl,?_⟩
    cases u <;> simp only [v,↓reduceIte,Bool.false_eq_true] at h ⊢ <;>
      funext i <;> have ht := congrFun h i <;>
      simp only [Pi.add_apply,Pi.neg_apply,Pi.zero_apply] at ht ⊢ <;> omega
  rintro ⟨rfl,h⟩
  cases u <;> simp only [v,↓reduceIte,Bool.false_eq_true] at h ⊢
  · rw [eq_neg_of_add_eq_zero_left h]
    abel
  rw [h,zero_add,zero_add]

theorem source (hz : Inside m z) (a : Axis) :
    cubeJ m (loc m (E a) z) 0 = start z + start (z+E a) := by
  rw [cube_symm,cubeJ,bonds,Fintype.sum_prod_type]
  have he (b : Axis) (u : Bool) :
      delta (b,u) = loc m (E a) z ↔ b=a ∧ (if u then z=0 else z+E a=0) :=
    eq_comm.trans (loc_odd hz _ _ _)
  simp only [step,zero_add,he,Fintype.sum_bool,↓reduceIte,
    Bool.false_eq_true,gauge,Pi.zero_apply,stagger,ZMod.val_zero,Nat.zero_mod,ite_self,prod_const_one,
    ite_and,Finset.sum_add_distrib,start]
  simp

end Routes

end Kondo
