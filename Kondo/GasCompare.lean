module

public import Kondo.GasForm
public import Kondo.GasOrder

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Polymer

open Kondo.Flow

variable {V : Type} [Fintype V] {M P D Y : Op V} {a b t : ℝ}

theorem Relative.order (h : Relative D P b) (hb : 0 ≤ b) (hp : 0 < minEnergy P)
    (hP : Pᵀ = P) (hD : Dᵀ = D) : Below D (b • P) := by
  have hn : Relative (-D) P b := by simpa using h.scale (-1)
  apply below_of_states
  intro ω hω
  have hg := form_pos hp hP (by simp [hD]) hn hb hω
  rw [map_neg,← sub_eq_add_neg] at hg
  rw [map_smul,smul_eq_mul]
  exact sub_nonneg.mp hg

theorem Below.nonneg {P : Op V} (hp : 0 < minEnergy P) : Below 0 P := by
  apply below_of_states
  intro ω hω
  rw [map_zero]
  exact hp.le.trans (minEnergy_le _ hω)

theorem Below.price {P : Op V} (h : Below 0 P) (hab : a ≤ b) : Below (a • P) (b • P) := by
  intro v
  have hx := h v
  rw [zero_mulVec,dotProduct_zero] at hx
  simp only [smul_mulVec,dotProduct_smul,smul_eq_mul]
  exact mul_le_mul_of_nonneg_right hab hx

end Polymer

end Kondo
