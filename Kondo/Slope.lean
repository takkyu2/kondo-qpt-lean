module

public import Kondo.LegMixed

@[expose] public section

noncomputable section

open Classical Matrix Finset

namespace Kondo

variable {V : Type} [Fintype V] {o : V → ℕ} {J : V → V → ℝ} {g u : ℝ}

theorem h_response (ho : Function.Injective o) (x y : V) (s : Bool) :
    anti (c o x s)ᵀ (comm (c o y s) (H o J g u)) =
      -(J y x • (1 : Op V)) +
        if x = y then atSite y (diagForce g u s) else 0 := by
  have he (A B C : Op V) : anti A (-B + C) = -anti A B + anti A C := by
    simp only [anti,mul_add,add_mul,mul_neg,neg_mul]
    abel
  have hx (k : V) : anti (c o x s)ᵀ (c o k s) = if k=x then 1 else 0 := by
    rw [anti,add_comm,car_mixed o ho]
    simp
  rw [comm_H_c ho,he,force_anti ho]
  congr 2
  have hr (A : Op V) (B : V → Op V) (v : V → ℝ) :
      anti A (∑ k, v k • B k) = ∑ k, v k • anti A (B k) := by
    simp only [anti,Finset.sum_mul,Finset.mul_sum,smul_mul_assoc,mul_smul_comm,
      smul_add,sum_add_distrib]
  rw [hr _ (fun k => c o k s)]
  simp [hx,smul_ite]

theorem slope_one (ho : Function.Injective o) (hs : ∀ i j, J i j = J j i)
    (i : V) (s : Bool) :
    anti (comm (H o J g u) (c o i s)ᵀ) (c o i s) -
      anti (comm (H o J g u) (c o i s)) (c o i s)ᵀ =
      (2:ℝ) • (-(J i i • (1 : Op V)) + atSite i (diagForce g u s)) := by
  have he := h_response (g := g) (u := u) (J := J) ho i i s
  rw [ite_eq_left rfl] at he
  have ht := congrArg Matrix.transpose he
  have hm (A B : Op V) : (anti A B)ᵀ = anti Bᵀ Aᵀ := by simp [anti]
  rw [hm,comm_trans,H_trans _ _ _ _ hs,transpose_transpose] at ht
  simp only [transpose_add,transpose_neg,transpose_smul,transpose_one,lift_transpose,
    diagForce_trans] at ht
  have hh (A B : Op V) : anti (-A) B = -anti B A := by
    rw [anti,anti,neg_mul,mul_neg,neg_add,add_comm]
  rw [ht,comm_swap (H _ _ _ _) (c _ _ _),hh,he,sub_neg_eq_add,two_smul]

theorem diag_difference (g u : ℝ) :
    diagForce g u false - diagForce g u true = g • locZ - (2*u) • elZ := by
  simp only [diagForce,nBar,Bool.not_true,Bool.not_false,sign_false,sign_true,elZ]
  module

/-- Local two-leg coefficient from the mean imaginary-time displacements
+a/4 and -a/4, including the exact Hubbard contribution. -/
theorem short_time (o : V → ℕ) (J : V → V → ℝ) (g u : ℝ) (ho : Function.Injective o)
    (hs : ∀ i j, J i j = J j i) (i : V) :
    ∑ s : Bool, ((if s then (-1:ℝ) else 1)/16) •
      (anti (comm (H o J g u) (c o i s)ᵀ) (c o i s) -
        anti (comm (H o J g u) (c o i s)) (c o i s)ᵀ) =
      (g/8) • atSite i locZ - (u/4) • atSite i elZ := by
  simp only [Fintype.sum_bool,slope_one ho hs,Bool.false_eq_true,↓reduceIte]
  have he := congrArg (atSite i) (diag_difference g u)
  rw [lift_sub,lift_sub,lift_smul,lift_smul] at he
  rw [← sub_add_cancel (atSite i (diagForce g u false))
        (atSite i (diagForce g u true)),he]
  module

end Kondo
