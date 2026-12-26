module

public import Kondo.Comm

@[expose] public section

noncomputable section

open Classical Matrix Finset

namespace Kondo

theorem plus_P : plus * singlet = 0 := by
  simp +decide [plus, raiseS, raising, singlet, mul_add, add_mul, mul_sub, E_mul]

theorem P_plus : singlet * plus = 0 := by
  simp +decide [plus, raiseS, raising, singlet, mul_add, add_mul, sub_mul, E_mul]
  module

theorem even_plus : EvenLocal plus := by
  rw [EvenLocal, parityQ, charge_square, sub_mul, mul_sub, mul_one, one_mul,
    smul_mul_assoc, mul_smul_comm]
  simp +decide [plus, raiseS, raising, mul_add, add_mul, E_mul]

theorem axial_eq : comm plus plusᵀ = (2:ℝ) • axial := by
  simp +decide [plus, axial, locZ, elZ, comm, raiseS, raising, lower, mul_add,
    add_mul, sub_mul, mul_sub, transpose_add, transpose_sub, E_mul]
  module

theorem charge_lower (s : Bool) : comm charge (lower s) = -lower s := by
  cases s <;> simp +decide [comm, charge, lower, mul_add, add_mul, sub_mul, mul_sub, E_mul] <;> abel

theorem charge_raise (s : Bool) : comm charge (lower s)ᵀ = (lower s)ᵀ := by
  rw [comm_swap, ← charge_trans, ← comm_trans, charge_lower]
  simp

theorem plus_lower (s : Bool) :
    comm plus (lower s) = if s then 0 else -lower true := by
  cases s <;> simp +decide [comm, plus, raiseS, raising, lower, mul_add, add_mul, sub_mul,
    mul_sub, E_mul] <;> abel

theorem plus_raise (s : Bool) :
    comm plus (lower s)ᵀ = if s then (lower false)ᵀ else 0 := by
  cases s <;> simp +decide [comm, plus, raiseS, raising, lower, mul_add, add_mul, sub_mul,
    mul_sub, transpose_add, transpose_sub, E_mul] <;> abel

variable {V : Type} [Fintype V]

@[simp] theorem lift_neg (i : V) (A : Atom) : atSite i (-A) = -atSite i A := by
  simpa using lift_sub i 0 A

theorem charge_car (o : V → ℕ) (i : V) (s : Bool) :
    comm (totalQ V) (c o i s) = -c o i s := by
  change comm (total V charge) _ = _
  rw [total_c evenCharge, charge_lower, lift_neg, mul_neg, c]

theorem charge_car_trans (o : V → ℕ) (i : V) (s : Bool) :
    comm (totalQ V) (c o i s)ᵀ = (c o i s)ᵀ := by
  change comm (total V charge) _ = _
  rw [total_ct evenCharge, charge_raise, c_trans]

theorem plus_car (o : V → ℕ) (i : V) (s : Bool) :
    comm (total V plus) (c o i s) = if s then 0 else -c o i true := by
  rw [total_c even_plus, plus_lower]
  cases s <;> simp [c]

theorem plus_car_trans (o : V → ℕ) (i : V) (s : Bool) :
    comm (total V plus) (c o i s)ᵀ = if s then (c o i false)ᵀ else 0 := by
  rw [total_ct even_plus, plus_raise]
  cases s <;> simp [c_trans]

theorem symmetry_H {X : Atom} (hx : X * singlet = 0) (hy : singlet * X = 0)
    (hz : EvenLocal X) (o : V → ℕ) (J : V → V → ℝ) (g u : ℝ)
    (hb : ∀ i j, ∑ s : Bool, comm (total V X) ((c o i s)ᵀ * c o j s) = 0) :
    total V X * H o J g u = H o J g u * total V X := by
  have ha (i : V) := comm_eq.mp (scalar_at hx hy hz i g u)
  have hk (i j : V) :
      ∑ s : Bool, total V X * ((c o i s)ᵀ * c o j s) =
      ∑ s : Bool, ((c o i s)ᵀ * c o j s) * total V X :=
    sub_eq_zero.mp (by simpa only [comm, sum_sub_distrib] using hb i j)
  simp only [H, kinetic, neg_mul, mul_neg, add_mul, mul_add, Finset.sum_mul, Finset.mul_sum,
    ha, smul_mul_assoc, mul_smul_comm, ← Finset.smul_sum, hk]

theorem charge_H (o : V → ℕ) (J : V → V → ℝ) (g u : ℝ) :
    totalQ V * H o J g u = H o J g u * totalQ V := by
  apply symmetry_H charge_singlet singlet_charge evenCharge
  intro i j
  change ∑ s : Bool, comm (totalQ V) ((c o i s)ᵀ * c o j s) = 0
  simp [comm_right, charge_car, charge_car_trans]

theorem plus_H (o : V → ℕ) (J : V → V → ℝ) (g u : ℝ) :
    total V plus * H o J g u = H o J g u * total V plus := by
  apply symmetry_H plus_P P_plus even_plus
  intro i j
  simp [comm_right, plus_car, plus_car_trans]

theorem minus_H (o : V → ℕ) (J : V → V → ℝ) (g u : ℝ) (hs : ∀ i j, J i j = J j i) :
    (total V plus)ᵀ * H o J g u = H o J g u * (total V plus)ᵀ := by
  simpa only [transpose_mul, H_trans o J g u hs] using congrArg Matrix.transpose (plus_H o J g u).symm

theorem total_su (V : Type) [Fintype V] :
    comm (total V plus) (total V plus)ᵀ = (2:ℝ) • total V axial := by
  have hs : (total V plus)ᵀ = ∑ i, atSite i plusᵀ := by simp [total, transpose_sum]
  rw [hs, comm, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib]
  change (∑ i, comm (total V plus) (atSite i plusᵀ)) = _
  simp only [total_local, axial_eq, lift_smul, ← Finset.smul_sum]
  rfl

end Kondo
