module

public import Kondo.Field

@[expose] public section

noncomputable section

open Classical Matrix Finset

namespace Kondo

@[simp] theorem tripZero_trans : tripZeroᵀ = tripZero := by simp [tripZero]; abel

@[simp] theorem tripZero_sq : tripZero * tripZero = tripZero := by
  simp +decide [tripZero, mul_add, add_mul, E_mul]
  module

theorem f_atom (g u : ℝ) :
    comm locZ (comm (g • exchange + (u/2) • (charge*charge)) locZ) =
    (g/2) • (singlet - tripZero) := by
  have hq : locZ * (charge * charge) = (charge * charge) * locZ := by
    rw [← mul_assoc, z_charge, mul_assoc, z_charge, mul_assoc]
  have he : comm (g • exchange + (u/2) • (charge * charge)) locZ =
      g • comm locZ singlet := by
    rw [exchange_split, comm, comm]
    simp [mul_add, add_mul, sub_mul, mul_sub, hq]
    module
  have ht : comm locZ (comm locZ singlet) = (1/2:ℝ) • (singlet - tripZero) := by
    rw [comm, comm, mul_sub, sub_mul, ← mul_assoc, mul_assoc singlet, z_square, mul_assoc]
    rw [z_diag]
    simp +decide [tripZero, singlet, mul_add, add_mul, sub_mul, mul_sub, E_mul]
    module
  rw [he, comm, mul_smul_comm, smul_mul_assoc, ← smul_sub]
  change g • comm locZ (comm locZ singlet) = _
  rw [ht, smul_smul, mul_one_div]

variable {V : Type} [Fintype V]

theorem at_comm (A B : Atom) (i : V) :
    comm (atSite i A) (atSite i B) = atSite i (comm A B) := by
  rw [comm, comm, lift_sub, lift_mul, lift_mul]

theorem z_response (o : V → ℕ) (J : V → V → ℝ) (g u : ℝ) (i : V) :
    comm (H o J g u) (atSite i locZ) =
    atSite i (comm (g • exchange + (u/2) • (charge * charge)) locZ) := by
  change comm (kinetic o J + total V _) _ = _
  rw [comm, add_mul, mul_add, z_kinetic, add_sub_add_left_eq_sub]
  exact total_local _ _ _

theorem comm_M_local (f : V → ℝ) (A : Atom) (i : V) :
    comm (M f) (atSite i A) = f i • atSite i (comm locZ A) := by
  rw [M, comm_sum, sum_eq_single i]
  · rw [comm_smul, at_comm]
  · intro j _ h
    rw [comm_smul, comm_eq.mpr (disjoint_sites h _ _), smul_zero]
  · simp

theorem comm_sumR {D : Type} (B : Op V) (A : D → Op V) (s : Finset D) :
    comm B (∑ i ∈ s, A i) = ∑ i ∈ s, comm B (A i) := by
  simp only [comm, Finset.sum_mul, Finset.mul_sum, Finset.sum_sub_distrib]

theorem comm_smulR (A B : Op V) (a : ℝ) : comm A (a • B) = a • comm A B := by
  rw [comm, comm, smul_mul_assoc, mul_smul_comm, smul_sub]

theorem f_sum (o : V → ℕ) (J : V → V → ℝ) (g u : ℝ) (f : V → ℝ) :
    comm (M f) (comm (H o J g u) (M f)) =
      ∑ i, (f i ^ 2 * (g/2)) • (P i - atSite i tripZero) := by
  conv_lhs => arg 2; arg 2; unfold M
  simp only [comm_sumR, comm_smulR, z_response, comm_M_local, f_atom,
    lift_smul, lift_sub, P, smul_smul, sq, mul_assoc]

theorem f_sum_bound (o : V → ℕ) (J : V → V → ℝ) (g u : ℝ) (f : V → ℝ)
    (hg : 0 ≤ g) {ω : Op V →ₗ[ℝ] ℝ} (h : State ω) :
    ω (comm (M f) (comm (H o J g u) (M f))) ≤ g/2 * ∑ i, f i^2 := by
  rw [f_sum, map_sum, Finset.mul_sum]
  apply sum_le_sum
  intro i _
  have ht := h.2.2 (atSite i tripZero)
  rw [lift_transpose, tripZero_trans, ← lift_mul, tripZero_sq] at ht
  rw [map_smul, smul_eq_mul, map_sub, mul_comm (g/2)]
  exact mul_le_of_le_one_right (by positivity) (by linarith [h.mass i, h.q i, h.t i])

end Kondo
