module

public import Kondo.CubicRows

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

def near (m : ℕ) (i : Cube m) := (cubeJ m 0 i)^2
def Q (k : Cube m) := energy (near m) k

theorem near_shift (i j : Cube m) : (cubeJ m i j)^2 = near m (j-i) := by
  let M := cubeMotion i false (Equiv.refl _)
  have ht (x : Cube m) : M.site x = x-i := rfl
  have hh := M.hop i j
  rw [ht,ht,sub_self] at hh
  rw [near,hh,mul_pow,mul_pow,sq (M.sign i),sq (M.sign j),M.sq,M.sq,one_mul,mul_one]

theorem near_sym (m : ℕ) : Sym (near m) := by
  intro i
  rw [← zero_sub i,← near_shift,cube_symm]
  rfl

theorem near_eigen (m : ℕ) :
    Readout.Eigen (fun i j => cubeJ m i j ^ 2) basis Q := by
  simp_rw [near_shift]
  exact (near_sym m).eigen

theorem near_sum (w : Cube m → ℝ) : ∑ i, near m i * w i = ∑ a, w (delta a) := by
  have ht (i : Cube m) : near m i = |cubeJ m 0 i| := by
    by_cases hi : cubeJ m 0 i = 0
    · simp [near,hi]
    obtain ⟨u,rfl⟩ := (cube_shell m).cover _ _ hi
    rw [near,← sq_abs,(cube_shell m).unit _ _,one_pow]
  simp only [ht,(cube_shell m).row,step,zero_add]

theorem Q_nn (k : Cube m) : 0 ≤ Q k := energy_nonneg (fun _ => sq_nonneg _) _

end Cubic

end Kondo
