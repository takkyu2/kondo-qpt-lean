module

public import Kondo.CubicShift
public import Kondo.CubicEigen
public import Kondo.CubicCoeff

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

def total (w : Cube m → ℝ) := ∑ i, w i

theorem cube_eigen (m : ℕ) (hd : 0 < d) :
    Readout.Eigen (freeK (cubeJ m) d) basis (energy (kernel m d)) := by
  rw [show freeK (cubeJ m) d = fun i j => kernel m d (j-i) from funext fun _ => funext (reduce hd _)]
  exact (kernel_sym m hd).eigen

theorem row_bound (hw : Sym w) (hr : ∑ z, |w z| ≤ 100) (i : Cube m) :
    ∑ j, |Interpolate.coeff basis (hat w) i j| ≤ 100 := by
  simp only [hw.recover]
  exact (Equiv.sum_comp (Equiv.subRight i) (fun z => |w z|)).trans_le hr

theorem hat_zero (w : Cube m → ℝ) : hat w 0 = total w := by
  simp only [hat,co,char_symm 0,char_zero,Complex.one_re,mul_one,total]

theorem energy_form (w : Cube m → ℝ) (k : Cube m) :
    energy w k = ∑ i, w i * (1-co k i) := by
  simp only [energy,hat,mul_sub,mul_one,sum_sub_distrib]

theorem energy_nonneg (hw : ∀ i, 0 ≤ w i) (k : Cube m) : 0 ≤ energy w k := by
  rw [energy_form]
  exact sum_nonneg fun i _ => mul_nonneg (hw i) (sub_nonneg.mpr (le_of_abs_le (co_abs k i)))

end Cubic

end Kondo
