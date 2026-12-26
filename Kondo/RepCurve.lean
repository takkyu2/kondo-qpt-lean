module

public import Kondo.InterpStep

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Rep

open Kondo.Flow

open DOS Levels

variable {V : Type} [Fintype V] {o : V → ℕ} {J K R : V → V → ℝ} {η : V → ℝ}
  {A B : Op V} {ω : Op V →ₗ[ℝ] ℝ}
  {g u a b c d r s t T ℓ : ℝ} {U : Matrix V V ℝ} {e : V → ℝ}

open Kondo.Path Thermo

def curve (o : V → ℕ) (J K R : V → V → ℝ) (η : V → ℝ) (g u s : ℝ) :=
  parabola (H o J 0 u + g^2 • rkky R η) (total V exchange) (rkky K η) 0 s

theorem curve_eq (o : V → ℕ) (J K R : V → V → ℝ) (η : V → ℝ) (g u s : ℝ) :
    curve o J K R η g u s =
      H o J s u + (g^2 • rkky R η + (0-s^2) • rkky K η) := by
  rw [curve,parabola,← H_linear o J s]
  abel

theorem curve_trans (hj : ∀ i j, J i j = J j i) (o : V → ℕ)
    (K R : V → V → ℝ) (η : V → ℝ) (g u s : ℝ) :
    (curve o J K R η g u s)ᵀ = curve o J K R η g u s := by
  rw [curve_eq,transpose_add,transpose_add,transpose_smul,transpose_smul,
    H_trans o J _ _ hj,rkky_trans,rkky_trans]

end Rep

end Kondo
