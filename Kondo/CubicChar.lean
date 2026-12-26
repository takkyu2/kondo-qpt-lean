module

public import Kondo.CubeMode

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

def grid (m : ℕ) : CubeFreq m ≃ Cube m where
  toFun := freq
  invFun x := (x 0,x 1,x 2)
  left_inv := by rintro ⟨a,b,c⟩; rfl
  right_inv x := by funext i; fin_cases i <;> rfl

def char (k x : Cube m) : ℂ := ∏ a, root (k a * x a)

@[simp] theorem char_unit (k x : Cube m) : ‖char k x‖ = 1 := by
  simp [char,norm_prod]

@[simp] theorem char_zero (k : Cube m) : char k 0 = 1 := by simp [char]

theorem char_symm (k x : Cube m) : char k x = char x k :=
  prod_congr rfl fun a _ => congrArg root (mul_comm (k a) (x a))

theorem char_add (k x y : Cube m) : char k (x+y) = char k x * char k y := by
  simp only [char,Pi.add_apply,mul_add,root_add,prod_mul_distrib]

@[simp] theorem char_neg (k x : Cube m) : char k (-x) = conj (char k x) := by
  simp [char]

theorem char_sum (x : Cube m) :
    (∑ k, char k x) = if x = 0 then (Fintype.card (Cube m) : ℂ) else 0 := by
  rw [← Equiv.sum_comp (grid m) (fun k => char k x),← Fintype.card_congr (grid m)]
  simpa only [cubeWave,standing,Pi.zero_apply,sub_zero,grid,char,Equiv.coe_fn_mk]
    using cubeWave_sum 0 x

def co (k x : Cube m) := (char k x).re
def si (k x : Cube m) := (char k x).im

@[simp] theorem co_neg (k x : Cube m) : co k (-x) = co k x := by simp [co]
@[simp] theorem si_neg (k x : Cube m) : si k (-x) = -si k x := by simp [si]

theorem co_abs (k x : Cube m) : |co k x| ≤ 1 :=
  (Complex.abs_re_le_norm _).trans_eq (char_unit k x)

theorem co_sum (x : Cube m) :
    (∑ k, co k x) = if x = 0 then (Fintype.card (Cube m) : ℝ) else 0 := by
  simp only [co,← Complex.re_sum,char_sum]
  split <;> simp only [Complex.natCast_re,Complex.zero_re]

theorem si_sum (x : Cube m) : ∑ k, si k x = 0 := by
  simp only [si,← Complex.im_sum,char_sum]
  split <;> simp only [Complex.natCast_im,Complex.zero_im]

end Cubic

end Kondo
