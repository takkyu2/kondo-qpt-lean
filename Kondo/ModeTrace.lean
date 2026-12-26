module

public import Kondo.ModeLimit
public import Kondo.NeelTest

@[expose] public section

noncomputable section

open Classical Matrix Finset
open scoped Matrix

namespace Kondo

namespace Readout

variable {V : Type} [Fintype V] {J K U : V → V → ℝ} {η f g v w e : V → ℝ}
  {ω : Op V →ₗ[ℝ] ℝ}

theorem mass_eq (η : V → ℝ) (ω : Op V →ₗ[ℝ] ℝ) (v : V → ℝ) :
    mass η ω v = ∑ i, ∑ j, v i*v j * (η i*η j*zz ω i j) := by
  simp only [mass,dir,M,Finset.sum_mul,Finset.mul_sum,smul_mul_assoc,mul_smul_comm,
    map_sum,map_smul,smul_eq_mul,zz]
  rw [sum_comm]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring

theorem mass_nn (hw : State ω) (η v : V → ℝ) : 0 ≤ mass η ω v := by
  have hz : (dir η v)ᵀ = dir η v := by
    simp only [dir,M,Matrix.transpose_sum,transpose_smul,lift_transpose,z_trans]
  exact (hw.2.2 (dir η v)).trans_eq (by rw [hz]; rfl)

theorem wsum (U : V → V → ℝ) (ω : Op V →ₗ[ℝ] ℝ) (η w : V → ℝ) :
    ∑ k, w k * mass η ω (U k) =
    ∑ i, ∑ j, (∑ k, w k * (U k i * U k j)) * (η i*η j*zz ω i j) := by
  simp only [mass_eq,Finset.mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_comm]
  simp only [Finset.sum_mul,mul_assoc]

theorem Eigen.parseval (h : Eigen K U e) (hw : State ω) (hp : ∀ i, η i * η i = 1) :
    ∑ k, mass η ω (U k) = (Fintype.card V : ℝ)/4 := by
  have hq := wsum U ω η (fun _ => 1)
  simp only [one_mul,h.2.1,ite_mul,zero_mul,sum_ite_eq,mem_univ,↓reduceIte,hp,hw.zz_self] at hq
  rw [hq,sum_const,card_univ,nsmul_eq_mul]
  ring

end Readout

end Kondo
