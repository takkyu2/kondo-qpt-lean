module

public import Kondo.CubicChar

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

/-- Real Hartley basis on the three dimensional torus. -/
def basis (k i : Cube m) :=
  (co k i + si k i)/√(Fintype.card (Cube m):ℝ)

theorem basis_symm (k i : Cube m) : basis k i = basis i k := by
  simp only [basis,co,si,char_symm k i]

theorem volume (m : ℕ) : 0 < (Fintype.card (Cube m) : ℝ) := by positivity

theorem split_basis (k i j : Cube m) :
    basis k i * basis k j =
      (co k (i-j) + si k (i+j)) / (Fintype.card (Cube m) : ℝ) := by
  rw [basis,basis,div_mul_div_comm,← sq,Real.sq_sqrt (volume _).le]
  congr 1
  simp only [co,si,sub_eq_add_neg,char_add,char_neg,Complex.mul_re,Complex.mul_im,
    Complex.conj_re,Complex.conj_im]
  ring

theorem basis_cols (i j : Cube m) :
    ∑ k, basis k i * basis k j = if i = j then 1 else 0 := by
  simp only [split_basis,← sum_div,sum_add_distrib,co_sum,si_sum,sub_eq_zero,add_zero]
  split
  · exact div_self (volume m).ne'
  exact zero_div _

theorem basis_rows (i j : Cube m) :
    ∑ k, basis i k * basis j k = if i = j then 1 else 0 := by
  simpa only [basis_symm i,basis_symm j] using basis_cols i j

end Cubic

end Kondo
