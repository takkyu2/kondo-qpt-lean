module

public import Kondo.LegSplit

@[expose] public section

noncomputable section

open Classical Matrix Finset

namespace Kondo

variable {V : Type} [Fintype V] {o : V → ℕ} {J : V → V → ℝ} {g u : ℝ}

theorem z_local_force (g u : ℝ) (s : Bool) :
    comm locZ (localForce g u s) = (g/2) • (comm locZ (turn s) * lower (!s)) := by
  have he : comm locZ (diagForce g u s) = 0 := by
    rw [comm_eq]
    simp only [diagForce,add_mul,mul_add,mul_smul_comm,smul_mul_assoc,nBar_z]
  have hz (t : Bool) : comm locZ (lower t) = 0 := comm_eq.mpr (z_lower t)
  rw [local_split]
  have ha (A B : Atom) : comm locZ (A+B) = comm locZ A + comm locZ B := by
    simp only [comm,mul_add,add_mul]
    abel
  have hr (c : ℝ) (A : Atom) : comm locZ (c • A) = c • comm locZ A := by
    rw [comm,comm,mul_smul_comm,smul_mul_assoc,smul_sub]
  rw [ha,comm_right,he,hz,zero_mul,mul_zero,zero_add,zero_add,
    hr,comm_right,hz,mul_zero,add_zero]

theorem z_force (o : V → ℕ) (j y : V) (s : Bool) :
    comm (atSite j locZ) (force o g u y s) =
      if y = j then (g/2) • (atSite y (comm locZ (turn s)) * c o y (!s)) else 0 := by
  have he : comm (atSite j locZ) (jw o y) = 0 := comm_eq.mpr (jw_even o y j z_even).symm
  rw [force,comm_right,he,zero_mul,zero_add]
  by_cases hy : y = j
  · subst j
    rw [ite_eq_left rfl,at_comm,z_local_force,lift_smul,mul_smul_comm,lift_mul,c,
      ← mul_assoc,jw_here,mul_assoc]
  rw [ite_eq_right hy,comm_eq.mpr (disjoint_sites (Ne.symm hy) _ _),mul_zero]

/-- Identity before taking the state in (L4). The commutator acts at y=j,
including when x is a different site. -/
theorem mixed_vertex (ho : Function.Injective o) (x y j : V) (s : Bool) :
    anti (atSite j locZ * c o x s)ᵀ (force o g u y s) =
      (if x = y then atSite y (diagForce g u s) * atSite j locZ else 0) +
      (if y = j then (g/2) •
        ((c o x s)ᵀ * atSite y (comm locZ (turn s)) * c o y (!s)) else 0) := by
  have he (A B C : Op V) : anti (A*B) C = anti A C * B + A * comm B C := by
    simp only [anti,comm,add_mul,mul_sub,mul_assoc]
    abel
  rw [transpose_mul,lift_transpose,z_trans,he,force_anti ho,z_force]
  split_ifs <;> simp [mul_assoc]

theorem force_wrong_site (o : V → ℕ) (i j : V) (h : i ≠ j) (s : Bool) :
    atSite i locZ * force o g u j s = force o g u j s * atSite i locZ :=
  comm_eq.mp ((z_force o i j s).trans (ite_eq_right (Ne.symm h)))

end Kondo
