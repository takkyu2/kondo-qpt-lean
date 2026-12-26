module

public import Kondo.Duo

@[expose] public section

noncomputable section

open Classical Matrix Finset

namespace Kondo

variable {V : Type} [Fintype V] {o : V → ℕ} {i j k : V} {I : Pattern V}
  {A B : Op V} {Y Z : Atom} {η : V → ℝ}


def quad (A : Op V) : Op V →ₗ[ℝ] ℝ where
  toFun X := vacEval V (Aᵀ * X * A)
  map_add' X Y := by rw [mul_add,add_mul,map_add]
  map_smul' t X := by simp

theorem quad_apply (A B : Op V) : quad A B = vacEval V (Aᵀ * B * A) := rfl

theorem quad_assoc (A B : Op V) : quad A B = vacEval V (Aᵀ * (B * A)) := by
  rw [quad_apply,mul_assoc]

theorem quad_eq {X Y : Op V} (h : X * A = Y * A) : quad A X = quad A Y := by
  rw [quad_assoc,h,← quad_assoc]

theorem quad_one (A : Op V) : quad A 1 = vacNorm A ^ 2 := by
  rw [quad_apply,mul_one,vnorm_sq]

theorem quad_kept (h : B * A = A) : quad A B = vacNorm A ^ 2 := by
  rw [quad_assoc,h,vnorm_sq]

theorem quad_zero (h : B * A = 0) : quad A B = 0 := by
  rw [quad_assoc,h,mul_zero,map_zero]

theorem quad_sandwich (A X B : Op V) : quad (B * A) X = quad A (Bᵀ * X * B) := by
  simp only [quad_apply,transpose_mul,mul_assoc]

theorem quad_trans (A X : Op V) : quad A Xᵀ = quad A X := by
  rw [quad_apply,quad_apply,← (vac_state V).2.1 (Aᵀ * X * A),transpose_mul,
    transpose_mul,transpose_transpose,mul_assoc]

theorem quad_sym (A X Y : Op V) (hx : Xᵀ = X) (hy : Yᵀ = Y) :
    quad A (X * Y) = quad A (Y * X) := by
  rw [← quad_trans,transpose_mul,hx,hy]

theorem quad_sq (A X : Op V) : quad A (Xᵀ * X) = vacNorm (X * A)^2 :=
  (vnorm_sq_mul X A).symm

theorem quad_nn (A X : Op V) : 0 ≤ quad A (Xᵀ * X) := by
  rw [quad_sq]
  exact sq_nonneg _

theorem quad_cs (A X Y : Op V) :
    (quad A (Xᵀ * Y))^2 ≤ quad A (Xᵀ * X) * quad A (Yᵀ * Y) := by
  simpa only [quad_apply,transpose_mul,mul_assoc] using (vac_state V).cs (X * A) (Y * A)

theorem quad_proj (A : Op V) (ht : Bᵀ = B) (hs : B * B = B) :
    quad A B = vacNorm (B * A)^2 := by
  rw [← quad_sq,ht,hs]

theorem quad_bounds (A : Op V) (ht : Bᵀ = B) (hs : B * B = B) :
    0 ≤ quad A B ∧ quad A B ≤ vacNorm A^2 := by
  refine ⟨by rw [quad_proj A ht hs]; exact sq_nonneg _,?_⟩
  have hh := quad_nn A (1-B)
  rw [transpose_sub,transpose_one,ht,sub_mul,one_mul,mul_sub,mul_one,hs,
    sub_self,sub_zero,map_sub,quad_one] at hh
  exact sub_nonneg.mp hh

theorem quad_P (A : Op V) (i : V) : quad A (P i) = vacNorm (P i * A)^2 :=
  quad_proj A (P_trans i) (P_sq i)
theorem quad_T (A : Op V) (i : V) : quad A (T i) = vacNorm (T i * A)^2 :=
  quad_proj A (T_trans i) (T_sq i)
theorem quad_Q (A : Op V) (i : V) : quad A (Q i) = vacNorm (Q i * A)^2 :=
  quad_proj A (Q_trans i) (Q_sq i)

end Kondo
