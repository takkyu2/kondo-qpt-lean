module

public import Kondo.RankPair

@[expose] public section

noncomputable section

open Classical Matrix Finset

namespace Kondo

variable {V : Type} [Fintype V] {o : V → ℕ} {i j k : V} {I : Pattern V}
  {A B : Op V} {Y Z : Atom} {η : V → ℝ}


theorem P_bond_T (ho : Function.Injective o) (h : i ≠ j) :
    P i * (bond o i j * T j * bond o i j) * P i =
    (3/4 : ℝ) • (P i * Q j) := by
  have he : P i * (bond o i j * occ j * bond o i j) * P i = P i * Q j := by
    rw [mul_assoc (bond o i j) (occ j),bond_occR ho h,← mul_assoc (bond o i j),
      mul_assoc,mul_assoc (bond o i j * bond o i j),← P_Q_comm h,← mul_assoc _ (P i),
      ← mul_assoc _ _ (Q j),← mul_assoc (P i) _ (P i),P_bond_sq ho h]
  rw [show T j = occ j - P j by rw [occ_parts]; abel,mul_sub,sub_mul,mul_sub,sub_mul,
    he,P_bond_return ho h]
  module

theorem mixed_gram (ho : Function.Injective o) (h : i ≠ j) :
    (P i * bond o i j * T j) * (P i * bond o i j * T j)ᵀ =
      (3/4 : ℝ) • (P i * Q j) := by
  rw [transpose_mul,transpose_mul,T_trans,P_trans,bond_trans,
    ← mul_assoc _ (T j) (bond o i j * P i),mul_assoc _ (T j) (T j),T_sq]
  rw [← P_bond_T ho h]
  simp only [mul_assoc]

theorem ratio_bound {Z U : Op V} {d : ℝ} (hd : 0 ≤ d)
    (hu : U * Z = Z) (he : Z * Zᵀ = d • U) (A : Op V) :
    vacNorm (Z * A)^2 ≤ d * vacNorm A^2 := by
  have ht : Zᵀ * Z * (Zᵀ * Z) = d • (Zᵀ * Z) := by
    rw [mul_assoc,← mul_assoc Z,he,smul_mul_assoc,hu,mul_smul_comm]
  rcases hd.eq_or_lt with h | h
  · subst d
    have hz : Z = 0 := by
      apply Matrix.trace_mul_conjTranspose_self_eq_zero_iff.mp
      rw [Matrix.conjTranspose_eq_transpose_of_trivial,he,zero_smul,trace_zero]
    simp [hz]
  have hn := quad_nn A (d • 1 - Zᵀ * Z)
  rw [transpose_sub,transpose_smul,transpose_one,transpose_mul,transpose_transpose,
    sub_mul,mul_sub,mul_sub,ht,smul_mul_assoc,smul_mul_assoc,mul_smul_comm,
    one_mul,one_mul,mul_smul_comm,mul_one,sub_self,sub_zero,map_sub,map_smul,
    map_smul,map_smul,smul_eq_mul,smul_eq_mul,smul_eq_mul,quad_one,quad_sq] at hn
  apply le_of_mul_le_mul_left _ h
  linarith

theorem QT_to_P (ho : Function.Injective o) (h : i ≠ j)
    (ht : T j * A = A) :
    vacNorm (P i * (bond o i j * A))^2 ≤ (3/4 : ℝ) * vacNorm A^2 := by
  have he : P i * Q j * (P i * bond o i j * T j) = P i * bond o i j * T j := by
    rw [← mul_assoc,← mul_assoc,keep_mul (P_Q_comm h) (P_sq i),mul_assoc (P i),
      bond_QR ho h,mul_assoc,mul_assoc,occ_T,← mul_assoc]
  simpa only [mul_assoc,ht] using
    ratio_bound (by norm_num) he (mixed_gram ho h) A

theorem QS_norm (ho : Function.Injective o) (h : i ≠ j)
    (hq : Q i * A = A) (hs : occ j * A = A) :
    vacNorm (bond o i j * A) = vacNorm A := by
  have he := congrArg (fun B => B * A) (bond_square_QS ho h)
  simp only [mul_assoc _ (occ j),hs,hq,mul_assoc _ (Q i * occ j)] at he
  apply (sq_eq_sq₀ (vnorm_nn _) (vnorm_nn _)).mp
  rw [← quad_sq,bond_trans]
  exact quad_kept he

theorem PS_norm (ho : Function.Injective o) (h : i ≠ j) (hp : P i * A = A) :
    vacNorm (bond o i j * A) = vacNorm A := by
  apply (sq_eq_sq₀ (vnorm_nn _) (vnorm_nn _)).mp
  have he := quad_sandwich A (bond o i j * bond o i j) (P i)
  rw [hp,P_trans,P_bond_sq ho h,quad_kept hp] at he
  rw [← quad_sq,bond_trans,he]

theorem PQ_to_P (ho : Function.Injective o) (h : i ≠ j) (hp : P i * A = A)
    (hq : Q j * A = A) :
    vacNorm (P j * (bond o i j * A))^2 = (1/4 : ℝ) * vacNorm A^2 := by
  have he := quad_sandwich A (bond o i j * P j * bond o i j) (P i)
  rw [hp,P_trans,P_bond_return ho h,map_smul,smul_eq_mul,
    quad_kept (show P i * Q j * A = A by rw [mul_assoc,hq,hp])] at he
  rw [← quad_P,quad_sandwich,bond_trans,he]

end Kondo
