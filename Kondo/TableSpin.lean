module

public import Kondo.CeilResponse

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Gas

open Kondo.Flow

variable {X V N : Type} [Fintype N] {L : X → X → ℝ} {b : ℝ}

def liftSpin (l : Wick.Factor N L b) : Wick.Factor (Bool × N) (diagonalSpin L) b where
  row x t := if t.1 = x.2 then l.row x.1 t.2 else 0
  col y t := if t.1 = y.2 then l.col y.1 t.2 else 0
  pos := l.pos
  eq := by
    rintro ⟨x,p⟩ ⟨y,q⟩
    cases p <;> cases q <;>
      simp [diagonalSpin,dotProduct,Fintype.sum_prod_type,← l.eq]
  rows := by
    rintro ⟨x,p⟩
    apply le_of_sq_le_sq _ l.pos
    cases p <;> simpa [size_sq,Fintype.sum_prod_type,Fintype.sum_bool] using
      pow_le_pow_left₀ (nonneg _) (l.rows x) 2
  cols := by
    rintro ⟨x,p⟩
    apply le_of_sq_le_sq _ l.pos
    cases p <;> simpa [size_sq,Fintype.sum_prod_type,Fintype.sum_bool] using
      pow_le_pow_left₀ (nonneg _) (l.cols x) 2

/-- Estimates on the free one-particle matrix alone. -/
def Split [Fintype X] [Fintype V] (π : X → V) (F : X → X → ℝ) (B σ dt β : ℝ) : Prop :=
  ∃ L : X → X → ℝ, Propagators π F L B σ dt β ∧
    ∃ (N : Type) (_ : Fintype N), Nonempty (Wick.Factor N L (B*σ))

end Gas

end Kondo
