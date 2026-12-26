module

public import Kondo.ChargeFrame

@[expose] public section

noncomputable section

open Classical Matrix Finset

namespace Kondo

variable {V : Type} [Fintype V] {o : V → ℕ} {i j k : V} {I : Pattern V}
  {A B : Op V} {Y Z : Atom} {η : V → ℝ}


def occ (i : V) := 1 - Q i

theorem occ_parts (i : V) : occ i = P i + T i := by rw [occ,T]; abel

@[simp] theorem occ_sq (i : V) : occ i * occ i = occ i := by
  simp [occ,sub_mul,mul_sub]

@[simp] theorem occ_trans (i : V) : (occ i)ᵀ = occ i := by simp [occ]
@[simp] theorem occ_P (i : V) : occ i * P i = P i := by simp [occ,sub_mul]
@[simp] theorem P_occ (i : V) : P i * occ i = P i := by simp [occ,mul_sub]
@[simp] theorem occ_T (i : V) : occ i * T i = T i := by simp [occ,sub_mul]
@[simp] theorem T_occ (i : V) : T i * occ i = T i := by simp [occ,mul_sub]
@[simp] theorem occ_Q (i : V) : occ i * Q i = 0 := by simp [occ,sub_mul]
@[simp] theorem Q_occ (i : V) : Q i * occ i = 0 := by simp [occ,mul_sub]

theorem occ_site (i : V) : occ i = atSite i (1 - charge * charge) := by
  rw [occ,Q,lift_sub,lift_one]

theorem P_comm (h : i ≠ j) : P i * P j = P j * P i := disjoint_sites h _ _
theorem Q_comm (h : i ≠ j) : Q i * Q j = Q j * Q i := disjoint_sites h _ _
theorem occ_comm (h : i ≠ j) : occ i * occ j = occ j * occ i := by
  rw [occ_site,occ_site,disjoint_sites h]
theorem P_Q_comm (h : i ≠ j) : P i * Q j = Q j * P i := disjoint_sites h _ _
theorem P_occ_comm (h : i ≠ j) : P i * occ j = occ j * P i := by
  rw [occ_site,P,disjoint_sites h]
theorem occ_Q_comm (h : i ≠ j) : occ i * Q j = Q j * occ i := by
  rw [occ_site,Q,disjoint_sites h]
theorem T_comm (h : i ≠ j) : T i * T j = T j * T i := by
  rw [← partAt_one,← partAt_one]
  exact disjoint_sites h _ _

theorem proj_mul {X Y : Op V} (h : X * Y = Y * X)
    (hx : X * X = X) (hy : Y * Y = Y) : X * Y * (X * Y) = X * Y := by
  rw [← mul_assoc,mul_assoc X Y,← h,← mul_assoc,hx,mul_assoc,hy]

theorem keep_mul {X Y : Op V} (h : X * Y = Y * X)
    (hx : X * X = X) : X * Y * X = X * Y := by rw [mul_assoc,← h,← mul_assoc,hx]

theorem pp_sq (h : i ≠ j) : P i * P j * (P i * P j) = P i * P j :=
  proj_mul (P_comm h) (P_sq i) (P_sq j)
theorem pp_trans (h : i ≠ j) : (P i * P j)ᵀ = P i * P j := by
  rw [transpose_mul,P_trans,P_trans,P_comm h]

theorem qq_sq (h : i ≠ j) : Q i * Q j * (Q i * Q j) = Q i * Q j :=
  proj_mul (Q_comm h) (Q_sq i) (Q_sq j)
theorem qq_trans (h : i ≠ j) : (Q i * Q j)ᵀ = Q i * Q j := by
  rw [transpose_mul,Q_trans,Q_trans,Q_comm h]

theorem tt_sq (h : i ≠ j) : T i * T j * (T i * T j) = T i * T j :=
  proj_mul (T_comm h) (T_sq i) (T_sq j)
theorem tt_trans (h : i ≠ j) : (T i * T j)ᵀ = T i * T j := by
  rw [transpose_mul,T_trans,T_trans,T_comm h]

theorem bond_Q (ho : Function.Injective o) (h : i ≠ j) :
    Q i * bond o i j = bond o i j * occ i := by
  rw [occ,mul_sub,mul_one,eq_sub_iff_add_eq,maj_bond ho h,mul_smul_comm,
    smul_mul_assoc,← smul_add,Finset.mul_sum,Finset.sum_mul,← sum_add_distrib]
  congr 1
  apply sum_congr rfl
  intro m _
  have he : Q i * maj o j (opposite m) = maj o j (opposite m) * Q i :=
    maj_even o h evenQ _
  rw [smul_mul_assoc,mul_smul_comm,← smul_add,mul_assoc (maj o i m),← he,
    ← mul_assoc,← mul_assoc,← add_mul,maj_flip]

theorem bond_occ (ho : Function.Injective o) (h : i ≠ j) :
    occ i * bond o i j = bond o i j * Q i := by
  rw [occ,sub_mul,one_mul,bond_Q ho h,occ,mul_sub,mul_one,sub_sub_cancel]

theorem bond_QR (ho : Function.Injective o) (h : i ≠ j) :
    Q j * bond o i j = bond o i j * occ j := by rw [bond_symm,bond_Q ho h.symm]

theorem bond_occR (ho : Function.Injective o) (h : i ≠ j) :
    occ j * bond o i j = bond o i j * Q j := by rw [bond_symm,bond_occ ho h.symm]

theorem bond_QQ (ho : Function.Injective o) (h : i ≠ j) :
    Q i * Q j * bond o i j = bond o i j * (occ i * occ j) := by
  rw [mul_assoc,bond_QR ho h,← mul_assoc,bond_Q ho h,mul_assoc]

theorem bond_SS (ho : Function.Injective o) (h : i ≠ j) :
    occ i * occ j * bond o i j = bond o i j * (Q i * Q j) := by
  rw [mul_assoc,bond_occR ho h,← mul_assoc,bond_occ ho h,mul_assoc]

end Kondo
