module

public import Kondo.Spin

@[expose] public section

noncomputable section

open Classical Matrix Finset

namespace Kondo

variable {V : Type} [Fintype V]

theorem total_trans (X : Atom) :
    (total V X)ᵀ = total V Xᵀ := by simp [total, transpose_sum]

theorem total_ann {X : Atom} (h : X * singlet = 0) :
    total V X *ᵥ vacuum V = 0 := by
  rw [total, Matrix.sum_mulVec]
  apply sum_eq_zero
  intro i _
  rw [← vac_P i, mulVec_mulVec, P, ← lift_mul, h, lift_zero, zero_mulVec]

theorem plus_vacuum (V : Type) [Fintype V] : total V plus *ᵥ vacuum V = 0 :=
  total_ann plus_P

theorem minus_vacuum (V : Type) [Fintype V] : (total V plus)ᵀ *ᵥ vacuum V = 0 := by
  rw [total_trans]
  exact total_ann (by simpa using congrArg Matrix.transpose P_plus)

theorem spin_from_pm {v : Config V → ℝ} (hp : total V plus *ᵥ v = 0)
    (hm : (total V plus)ᵀ *ᵥ v = 0) : SpinZero v := by
  refine ⟨hp, hm, ?_⟩
  have hx := congrArg (fun A : Op V => A *ᵥ v) (total_su V)
  simp only [comm, sub_mulVec, ← mulVec_mulVec, hp, hm, mulVec_zero, sub_zero, smul_mulVec] at hx
  exact (smul_eq_zero.mp hx.symm).resolve_left (by norm_num)

theorem spin_vacuum (V : Type) [Fintype V] : SpinZero (vacuum V) :=
  spin_from_pm (plus_vacuum V) (minus_vacuum V)

end Kondo
