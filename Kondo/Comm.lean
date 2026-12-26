module

public import Kondo.Spectrum

@[expose] public section

noncomputable section

open Classical Matrix Finset

namespace Kondo

variable {ι : Type} [Fintype ι] {D : Type}

def comm (A B : Matrix ι ι ℝ) := A * B - B * A
def anti (A B : Matrix ι ι ℝ) := A * B + B * A

theorem comm_eq {A B : Matrix ι ι ℝ} : comm A B = 0 ↔ A * B = B * A :=
  sub_eq_zero

theorem comm_swap (A B : Matrix ι ι ℝ) : comm A B = -comm B A := by
  simp [comm]

theorem comm_left (A B C : Matrix ι ι ℝ) : comm (A*B) C = A * comm B C + comm A C * B := by
  simp only [comm, mul_sub, sub_mul, mul_assoc]
  abel

theorem comm_right (A B C : Matrix ι ι ℝ) : comm A (B*C) = comm A B * C + B * comm A C := by
  simp only [comm, mul_sub, sub_mul, mul_assoc]
  abel

theorem comm_trans (A B : Matrix ι ι ℝ) : (comm A B)ᵀ = comm Bᵀ Aᵀ := by
  simp [comm]

theorem comm_smul (A B : Matrix ι ι ℝ) (a : ℝ) : comm (a • A) B = a • comm A B := by
  rw [comm, comm, smul_mul_assoc, mul_smul_comm, smul_sub]

theorem comm_sum (A : D → Matrix ι ι ℝ) (B : Matrix ι ι ℝ) (s : Finset D) :
    comm (∑ i ∈ s, A i) B = ∑ i ∈ s, comm (A i) B := by
  simp only [comm, Finset.sum_mul, Finset.mul_sum, Finset.sum_sub_distrib]

variable {V : Type} [Fintype V]

theorem total_local (X A : Atom) (i : V) :
    comm (total V X) (atSite i A) = atSite i (comm X A) := by
  rw [total, comm_sum, Finset.sum_eq_single i]
  · rw [comm, comm, lift_sub, lift_mul, lift_mul]
  · intro j _ hj
    exact comm_eq.mpr (disjoint_sites hj _ _)
  · simp

theorem total_jw {X : Atom} (h : EvenLocal X) (o : V → ℕ) (i : V) :
    comm (total V X) (jw o i) = 0 := by
  rw [total, comm_sum]
  exact sum_eq_zero fun j _ => comm_eq.mpr (jw_even o i j h).symm

theorem total_odd {X : Atom} (h : EvenLocal X) (o : V → ℕ) (i : V) (A : Atom) :
    comm (total V X) (jw o i * atSite i A) = jw o i * atSite i (comm X A) := by
  rw [comm_right, total_jw h, zero_mul, zero_add, total_local]

theorem total_c {X : Atom} (h : EvenLocal X) (o : V → ℕ) (i : V) (s : Bool) :
    comm (total V X) (c o i s) = jw o i * atSite i (comm X (lower s)) := total_odd h o i _

theorem total_ct {X : Atom} (h : EvenLocal X) (o : V → ℕ) (i : V) (s : Bool) :
    comm (total V X) (c o i s)ᵀ = jw o i * atSite i (comm X (lower s)ᵀ) := by
  rw [c_trans, total_odd h]

theorem scalar_at {X : Atom} (h1 : X * singlet = 0) (h2 : singlet * X = 0)
    (h3 : EvenLocal X) (i : V) (g u : ℝ) :
    comm (total V X) (atSite i (g • exchange + (u/2) • (charge*charge))) = 0 := by
  have hh : X * (charge * charge) = charge * charge * X := by
    unfold EvenLocal at h3
    rw [parityQ, sub_mul, mul_sub, one_mul, mul_one, smul_mul_assoc,
      mul_smul_comm] at h3
    exact smul_right_injective _ (show (2:ℝ) ≠ 0 by norm_num) (sub_left_inj.mp h3).symm
  rw [total_local, comm, exchange_split]
  simp [mul_add, add_mul, mul_sub, sub_mul, hh, h1, h2]

end Kondo
