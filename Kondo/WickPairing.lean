module

public import Kondo.WickGram

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Wick

open Kondo.Flow

variable {I V : Type} [Fintype V] {F : I → I → ℝ} {b : ℝ}

/-- The first leg of the two-point function is an annihilator.
For creation first use the negative transpose. -/
def pairing (F : I → I → ℝ) (x y : Bool × I) : ℝ :=
  if x.1 then (if y.1 then 0 else -F y.2 x.2)
  else (if y.1 then F x.2 y.2 else 0)

theorem pairing_skew (F : I → I → ℝ) (x y : Bool × I) :
    pairing F y x = -pairing F x y := by
  simp only [pairing]
  split_ifs <;> simp

structure Factor (V : Type) [Fintype V] (F : I → I → ℝ) (b : ℝ) where
  row : I → V → ℝ
  col : I → V → ℝ
  pos : 0 ≤ b
  eq : ∀ x y, row x ⬝ᵥ col y = F x y
  rows : ∀ x, size (row x) ≤ b
  cols : ∀ x, size (col x) ≤ b

def Factor.gram (l : Factor V F b) : Gram (Bool × V) (pairing F) b where
  left x t := if t.1 = x.1 then (if x.1 then -l.col x.2 t.2 else l.row x.2 t.2) else 0
  right y t := if t.1 = y.1 then 0 else (if y.1 then l.col y.2 t.2 else l.row y.2 t.2)
  pos := l.pos
  skew := pairing_skew _
  eq := by
    rintro ⟨p,x⟩ ⟨q,y⟩
    cases p <;> cases q <;>
      simp [pairing,dotProduct,Fintype.sum_prod_type,← l.eq,mul_comm]
  left_le := by
    rintro ⟨p,x⟩
    apply le_of_sq_le_sq _ l.pos
    cases p
    · simpa [size_sq,Fintype.sum_prod_type,Fintype.sum_bool] using
        pow_le_pow_left₀ (nonneg _) (l.rows x) 2
    · simpa [size_sq,Fintype.sum_prod_type,Fintype.sum_bool] using
        pow_le_pow_left₀ (nonneg _) (l.cols x) 2
  right_le := by
    rintro ⟨p,x⟩
    apply le_of_sq_le_sq _ l.pos
    cases p
    · simpa [size_sq,Fintype.sum_prod_type,Fintype.sum_bool] using
        pow_le_pow_left₀ (nonneg _) (l.rows x) 2
    · simpa [size_sq,Fintype.sum_prod_type,Fintype.sum_bool] using
        pow_le_pow_left₀ (nonneg _) (l.cols x) 2

end Wick

end Kondo
