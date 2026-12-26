module

public import Kondo.WindowBasic

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Window

open Kondo.Cubic DOS Real Routes CWalk
open scoped ComplexConjugate

variable {m n i j l N : ℕ} {x y z a b d : ℝ} {u w f : Cube m → ℝ}

theorem inv_bound (hx : x < 1) (hy : |y| ≤ 1)
    (hz : z = 0.98792*x+0.01208*y) :
    (1-z)⁻¹ ≤ 1+z + 0.98792*((1-x)⁻¹-1-x) +
      (2*0.01208)*(y*x+((1-x)⁻¹-1-x)) + (0.01208^2/0.98792)*(1-x)⁻¹ := by
  have hb := le_of_abs_le hy
  have h₁ : 0 < 1-x := sub_pos.mpr hx
  have h₂ : 0.98792*(1-x) ≤ 1-z := by linarith only [hz,hb]
  have h₃ : 0 < 1-z := lt_of_lt_of_le (by positivity) h₂
  have hsq : y^2 ≤ 1 := by
    rw [← sq_abs]
    exact pow_le_one₀ (abs_nonneg _) hy
  calc
    _ = 1+z + z^2/(1-z) := by field_simp; ring
    _ ≤ 1+z + z^2/(0.98792*(1-x)) := by gcongr
    _ ≤ _ := by
      rw [hz]
      field_simp
      linarith only [hsq,mul_le_of_le_one_right (sq_nonneg x) hb]

end Window

end Kondo
