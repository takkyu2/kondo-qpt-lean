module

public import Kondo.CubicSym
public import Kondo.ReadMode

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

def energy (w : Cube m → ℝ) (k : Cube m) := (∑ i, w i) - hat w k

theorem basis_add (i j k : Cube m) :
    basis k (i+j) = basis k i * co k j +
      ((co k i - si k i)/√(Fintype.card (Cube m):ℝ)) * si k j := by
  simp only [basis,co,si,char_add,Complex.mul_re,Complex.mul_im]
  ring

theorem Sym.action (hw : Sym w) (i k : Cube m) :
    ∑ j, w (j-i) * basis k j = hat w k * basis k i := by
  rw [← Equiv.sum_comp (Equiv.addLeft i) (fun j => w (j-i) * basis k j)]
  simp only [Equiv.coe_addLeft,add_sub_cancel_left,basis_add,mul_add,sum_add_distrib,
    mul_left_comm (w _) (basis _ _),mul_left_comm (w _) ((_ - _)/_),
    ← Finset.mul_sum,hw.odd,mul_zero,add_zero,hat]
  rw [mul_comm]

theorem Sym.eigen (hw : Sym w) :
    Readout.Eigen (fun i j => w (j-i)) basis (energy w) := by
  refine ⟨fun i j => ?_,fun i j => ?_,fun k i => ?_⟩
  · rw [basis_rows]; split_ifs <;> rfl
  · rw [basis_cols]; split_ifs <;> rfl
  simp only [mul_sub,sum_sub_distrib,← Finset.sum_mul,hw.action,energy,sub_mul]
  rw [show (∑ j, w (j-i)) = ∑ j, w j from Equiv.sum_comp (Equiv.subRight i) w]

end Cubic

end Kondo
