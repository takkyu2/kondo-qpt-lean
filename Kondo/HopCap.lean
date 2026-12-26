module

public import Kondo.SlowSpin
public import Kondo.PairGram

@[expose] public section

noncomputable section

open Classical Matrix Finset
open scoped Matrix

namespace Kondo

open Kondo.Flow

variable {V : Type} [Fintype V] {o : V → ℕ} {J K : V → V → ℝ} {η : V → ℝ}
  {A B : Op V} {g u a b : ℝ}

theorem Cap.ortho {X : Op V} (hx : Xᵀ * X = 1) : Cap X 1 := by
  refine ⟨zero_le_one,fun y => ?_⟩
  rw [one_mul]
  apply le_of_sq_le_sq _ (nonneg _)
  rw [Cap.gram,hx,one_mulVec,dot_sq]

theorem cap_bond (ho : Function.Injective o) {i j : V} (h : i ≠ j) :
    Cap (bond o i j) 2 := by
  rw [maj_bond ho h]
  have hm (m : Leg) : Cap (phase m • (maj o i m * maj o j (opposite m))) 1 := by
    apply Cap.ortho
    rw [transpose_smul,smul_mul_assoc,mul_smul_comm,smul_smul,phase_sq,one_smul,
      transpose_mul,← mul_assoc,Matrix.mul_assoc _ (maj o i m)ᵀ,maj_norm,mul_one,maj_norm]
  have hh := Cap.sum univ (fun m _ => hm m)
  norm_num [Leg] at hh
  exact (hh.scale (-1/2)).mono (by norm_num)

theorem Cap.of_pair {X Y : Op V} (ha : 0 ≤ a)
    (h : Xᵀ * X + Yᵀ * Y = a^2 • (1 : Op V)) : Cap X a := by
  refine ⟨ha,fun y => ?_⟩
  apply le_of_sq_le_sq _ (mul_nonneg ha (nonneg _))
  calc
    _ ≤ size (X *ᵥ y)^2 + size (Y *ᵥ y)^2 := le_add_of_nonneg_right (sq_nonneg _)
    _ = _ := by
      rw [Cap.gram,Cap.gram,← dotProduct_add,← add_mulVec,h,smul_mulVec,one_mulVec,
        dotProduct_smul,smul_eq_mul,dot_sq,mul_pow]

theorem cap_vertex (i : V) (hg : 0 ≤ g) (hu : 0 ≤ u) :
    Cap (atSite i (vertex g u)) (3*g/4+u/2) := by
  have hx : Cap (atSite i exchange) (3/4) := by
    have hx : atSite i exchange = (-3/4:ℝ) • P i + (1/4:ℝ) • T i := by
      rw [exchange_split,lift_sub,lift_smul,lift_sub,lift_one,T,P,Q]
      module
    rw [hx]
    apply Cap.of_pair (Y := Real.sqrt (1/2) • T i + (3/4:ℝ) • Q i) (by norm_num)
    simp only [transpose_add,transpose_smul,T_trans,Q_trans,P_trans,mul_add,add_mul,
      mul_smul_comm,smul_mul_assoc,PT,TP,QT,TQ,T_sq,Q_sq,P_sq,smul_zero,add_zero,zero_add,
      smul_smul,Real.mul_self_sqrt (by norm_num : (0:ℝ) ≤ 1/2)]
    rw [← complete i]
    module
  have hq : Cap (Q i) 1 := by
    apply Cap.of_pair (Y := P i + T i) zero_le_one
    simp only [transpose_add,P_trans,T_trans,Q_trans,mul_add,add_mul,PT,TP,P_sq,Q_sq,T_sq,
      zero_add,add_zero,one_pow,one_smul]
    rw [← complete i]
    abel
  rw [vertex,lift_add,lift_smul,lift_smul]
  exact ((hx.scale g).add (hq.scale (u/2))).mono (by
    rw [abs_of_nonneg hg,abs_of_nonneg (by positivity : 0 ≤ u/2)]
    exact le_of_eq (by ring))

end Kondo
