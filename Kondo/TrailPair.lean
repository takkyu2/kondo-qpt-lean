module

public import Kondo.TrailAnti

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Growth

open Kondo.Flow Pulse

variable {V : Type} [Fintype V] {o : V → ℕ} {J K : V → V → ℝ}
  {i j : V} {g u a : ℝ} {n : ℕ} {S R : Finset V} {X : Op V}

theorem scaled_sep {A B : Op V}
    (h : A * B = -(B * A) ∧ A * Bᵀ = -(Bᵀ * A)) (b c : ℝ) :
    b • A * c • B = -(c • B * b • A) ∧
    b • A * (c • B)ᵀ = -((c • B)ᵀ * b • A) := by
  simp only [transpose_smul,smul_mul_assoc,mul_smul_comm,h.1,h.2,smul_neg,smul_smul,
    mul_comm b c,and_self]

end Growth

end Kondo
