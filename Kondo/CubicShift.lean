module

public import Kondo.CubicSym
public import Kondo.SignedCov
public import Kondo.CubeOrbit
public import Kondo.LogTail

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

def kernel (m : ℕ) (d : ℝ) := freeK (cubeJ m) d 0

theorem reduce (hd : 0 < d) (i j : Cube m) : freeK (cubeJ m) d i j = kernel m d (j-i) := by
  let M := cubeMotion i false (Equiv.refl _)
  have ht (x : Cube m) : M.site x = x-i := rfl
  have hh := Mirror.cov_kernel M.site cube_symm cube_symm M.sq M.hop hd i j
  rw [ht,ht,sub_self] at hh
  exact hh.symm

theorem kernel_sym (m : ℕ) (hd : 0 < d) : Sym (kernel m d) := by
  intro i
  have hh := reduce hd i 0
  rw [zero_sub,kernel_symmetric cube_symm] at hh
  exact hh.symm

theorem kernel_nonneg (m : ℕ) (hd : 0 < d) (x : Cube m) : 0 ≤ kernel m d x :=
  (cutoff_kernel cube_symm (cube_bip m) hd).2.1 _ _

theorem kernel_perm (hd : 0 < d) (σ : Equiv.Perm Axis) (i : Cube m) :
    kernel m d (move σ i) = kernel m d i := by
  let M := cubeMotion (0 : Cube m) false σ
  have ht (x : Cube m) : M.site x = move σ x := by
    change move σ (x-0) = _
    rw [sub_zero]
  have hh := Mirror.cov_kernel M.site cube_symm cube_symm M.sq M.hop hd 0 i
  rw [ht,ht,show move σ (0:Cube m) = 0 from rfl] at hh
  exact hh

end Cubic

end Kondo
