module

public import Kondo.Zero

@[expose] public section

noncomputable section

open Classical Matrix Finset

namespace Kondo

theorem z_diag : locZ = (1/2:ℝ) •
    (E 2 2 + E 1 1 + E 4 4 + E 6 6 - (E 0 0 + E 3 3 + E 5 5 + E 7 7)) := by
  simp +decide [locZ, raiseS, transpose_add, add_mul, mul_add, E_mul]

theorem z_lower (s : Bool) : locZ * lower s = lower s * locZ := by
  rw [z_diag]
  cases s <;> simp +decide [lower, mul_add, add_mul, sub_mul, mul_sub, E_mul] <;> module

theorem z_charge : locZ * charge = charge * locZ := by
  rw [z_diag]
  simp +decide [charge, mul_add, add_mul, sub_mul, mul_sub, E_mul]
  module

theorem z_even : EvenLocal locZ := by
  rw [EvenLocal, parityQ, sub_mul, mul_sub, one_mul, mul_one, smul_mul_assoc,
    mul_smul_comm, mul_assoc, ← z_charge, ← mul_assoc, ← z_charge, mul_assoc]

@[simp] theorem z_trans : locZᵀ = locZ := by simp [locZ]

theorem z_plus : comm plus raiseSᵀ = (2:ℝ) • locZ := by
  simp +decide [comm, plus, raiseS, locZ, raising, mul_add, add_mul, transpose_add, E_mul]
  module

theorem z_square : locZ * locZ = (1/4:ℝ) • (1 : Atom) := by
  rw [identity8, z_diag]
  simp +decide [mul_add, add_mul, mul_sub, sub_mul, E_mul]
  module

variable {V : Type} [Fintype V] {i j : V}

theorem z_c (o : V → ℕ) (i j : V) (s : Bool) :
    atSite i locZ * c o j s = c o j s * atSite i locZ := by
  by_cases he : i = j
  · subst j
    rw [c, ← mul_assoc, ← jw_here, mul_assoc, ← lift_mul, z_lower,
      lift_mul, mul_assoc]
  · exact site_even_c o he z_even s

theorem z_ct (o : V → ℕ) (i j : V) (s : Bool) :
    atSite i locZ * (c o j s)ᵀ = (c o j s)ᵀ * atSite i locZ := by
  simpa using congrArg Matrix.transpose (z_c o i j s).symm

theorem z_kinetic (o : V → ℕ) (J : V → V → ℝ) (i : V) :
    atSite i locZ * kinetic o J = kinetic o J * atSite i locZ := by
  have h (j k : V) (s : Bool) : atSite i locZ * ((c o j s)ᵀ * c o k s) =
      (c o j s)ᵀ * c o k s * atSite i locZ := by
    rw [← mul_assoc, z_ct, mul_assoc, z_c, mul_assoc]
  simp only [kinetic, neg_mul, mul_neg, Finset.mul_sum, Finset.sum_mul,
    smul_mul_assoc, mul_smul_comm, h]

@[simp] theorem M_trans (f : V → ℝ) : (M f)ᵀ = M f := by simp [M, transpose_sum]

theorem M_Q (f : V → ℝ) : totalQ V * M f = M f * totalQ V := by
  have h (i : V) : totalQ V * atSite i locZ = atSite i locZ * totalQ V := by
    apply comm_eq.mp
    change comm (total V charge) _ = 0
    rw [total_local, comm, z_charge, sub_self, lift_zero]
  simp only [M, Finset.sum_mul, Finset.mul_sum, smul_mul_assoc, mul_smul_comm, h]

theorem SpinZero.site {v : Config V → ℝ} (h : SpinZero v) (i : V) :
    v ⬝ᵥ atSite i locZ *ᵥ v = 0 := by
  have he := total_local plus raiseSᵀ i
  rw [z_plus, lift_smul, comm] at he
  have hx := congrArg (fun A : Op V => v ⬝ᵥ A *ᵥ v) he
  simp only [sub_mulVec, ← mulVec_mulVec, h.1, mulVec_zero, sub_zero,
    smul_mulVec, dotProduct_smul, smul_eq_mul] at hx
  rw [dotProduct_mulVec, ← mulVec_transpose, h.2.1, zero_dotProduct] at hx
  linarith

theorem SpinZero.moment {v : Config V → ℝ} (h : SpinZero v) (f : V → ℝ) :
    v ⬝ᵥ M f *ᵥ v = 0 := by
  simp [M, Matrix.sum_mulVec, dotProduct_sum, smul_mulVec, h.site]

end Kondo
