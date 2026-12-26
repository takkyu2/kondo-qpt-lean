module

public import Kondo.ReadMode

@[expose] public section

noncomputable section

open Classical Matrix Finset
open scoped Matrix

namespace Kondo

namespace Readout

variable {V : Type} [Fintype V] {J K U : V → V → ℝ} {η f g v w e : V → ℝ}
  {ω : Op V →ₗ[ℝ] ℝ}

theorem Eigen.laplace (h : Eigen K U e) (A : V → Op V) (i : V) :
    (∑ j, K i j • ((∑ k, U k i • A k) - ∑ k, U k j • A k)) =
      ∑ k, e k • (U k i • A k) := by
  simp only [← sum_sub_distrib,← sub_smul,Finset.smul_sum,smul_smul]
  rw [sum_comm]
  simp only [← Finset.sum_smul,h.2.2]

theorem Eigen.act (h : Eigen K U e) (A B : V → Op V) :
    (∑ i, ∑ j, K i j •
      (((∑ k, U k i • A k) - ∑ k, U k j • A k) * B i)) =
      ∑ k, e k • (A k * ∑ i, U k i • B i) := by
  simp only [← smul_mul_assoc,← Finset.sum_mul,h.laplace]
  simp only [Finset.sum_mul]
  rw [sum_comm]
  simp only [Finset.mul_sum,smul_mul_assoc,mul_smul_comm,smul_smul,mul_comm]

theorem Eigen.probe (h : Eigen K U e) (A : V → Op V) (η : V → ℝ) (k : V) :
    (∑ i, U k i • (η i • atSite i locZ - (1/2:ℝ) • ∑ l, U l i • A l)) =
      dir η (U k) - (1/2:ℝ) • A k := by
  simp only [smul_sub,sum_sub_distrib,← dir_sum]
  simp_rw [smul_comm (U k _) (1/2:ℝ)]
  rw [← Finset.smul_sum,h.project]

theorem Eigen.operator (h : Eigen K U e) (η f g : V → ℝ) :
    gain K η (scale U f) (scale U g) =
      ∑ k, (e k * (f k * g k - (f k * g k)^2/2)) • (dir η (U k) * dir η (U k)) := by
  simp only [gain,Nat.cast_ofNat,output_spec]
  rw [h.act]
  refine sum_congr rfl fun k _ => ?_
  rw [h.probe]
  simp only [mul_sub,mul_smul_comm,smul_mul_assoc]
  module

end Readout

end Kondo
