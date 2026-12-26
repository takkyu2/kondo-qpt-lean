module

public import Kondo.CubicSym
public import Kondo.InterpSpectral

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

def coeff (w : Cube m → ℝ) (x : Cube m) := τ (fun k => w k * co k x)

theorem coeff_sym (w : Cube m → ℝ) : Sym (coeff w) := by
  intro z
  simp only [coeff,co_neg]

@[simp] theorem coeff_zero (w : Cube m → ℝ) : coeff w 0 = τ w := by
  simp [coeff,co]

theorem Sym.coeff (hw : Sym w) (i j : Cube m) :
    Interpolate.coeff basis w i j = Cubic.coeff w (i-j) := by
  have h : (∑ k, w k * si k (i+j)) = 0 := by
    simp_rw [si_symm _ (i+j)]
    exact hw.odd _
  simp only [Interpolate.coeff,mul_assoc,split_basis,mul_div_assoc',mul_add,← sum_div,
    sum_add_distrib,h,add_zero,Cubic.coeff,τ]

theorem Sym.recover (hw : Sym w) (i j : Cube m) :
    Interpolate.coeff basis (hat w) i j = w (j-i) := by
  rw [(hat_sym w).coeff,Cubic.coeff,hw.reflect,← neg_sub j i,hw]

end Cubic

end Kondo
