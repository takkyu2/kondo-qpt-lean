module

public import Kondo.CubicRows
public import Kondo.ColdSum

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Cubic

open DOS Real
open scoped ComplexConjugate

variable {m n N : ℕ} {d s x y g T : ℝ} {K : Cube m → Cube m → ℝ}
  {w f v : Cube m → ℝ}

open Diffusion

theorem row (hd : 0 < d) (i : Cube m) :
    (∑ j, freeK (cubeJ m) d i j) = total (kernel m d) := by
  simp only [reduce hd]
  exact Equiv.sum_comp (Equiv.subRight i) (kernel m d)

theorem kernel_action (hd : 0 < d) (k : Cube m) :
    Matrix.of (freeK (cubeJ m) d) *ᵥ basis k = hat (kernel m d) k • basis k := by
  funext i
  simp only [Matrix.mulVec,dotProduct,Matrix.of_apply,reduce hd,Pi.smul_apply,smul_eq_mul]
  exact (kernel_sym m hd).action i k

def shifted (m : ℕ) (d a : ℝ) :=
  Matrix.of (freeK (cubeJ m) d) - (a/8) • (1 : Matrix (Cube m) (Cube m) ℝ)

theorem shifted_mass (hd : 0 < d) (a : ℝ) (k : Cube m)
    (ω : Op (Cube m) →ₗ[ℝ] ℝ) :
    mixed (shifted m d a * spin cubeColor ω) (basis k) (basis k) =
      (hat (kernel m d) k-a/8)*Readout.mass cubeColor ω (basis k) := by
  have ht : (shifted m d a)ᵀ = shifted m d a := by
    simp only [shifted,transpose_sub,transpose_smul,transpose_one]
    congr 1
    ext i j
    exact DOS.kernel_symmetric cube_symm _ j i
  rw [← Cold.spin_mass,mixed,← mulVec_mulVec,dotProduct_mulVec,← mulVec_transpose,ht]
  rw [shifted,sub_mulVec,kernel_action hd,smul_mulVec,one_mulVec,← sub_smul,
    smul_dotProduct,smul_eq_mul]
  rfl

end Cubic

end Kondo
