module

public import Kondo.RouteHop

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Routes

open DOS Real
open scoped ComplexConjugate

variable {m n l i j r : ℕ} {s d g q : ℝ}

theorem equation (x : Cube m) (hs : 0 < s) :
    let f := fun y => freeR (cubeJ m) s y 0
    ((s^2+6:ℝ):ℂ)*f x + (∑ a, (f (x+delta (a,true)+delta (a,true)) +
        f (x-delta (a,true)-delta (a,true)))) =
      cubeJ m x 0 - Complex.I * s * (if x = 0 then 1 else 0) := by
  let f := fun y => freeR (cubeJ m) s y 0
  have he := congrArg (fun P : Matrix (Cube m) (Cube m) ℂ => P x 0) (remainder_eq cube_symm hs)
  have hh : ((hopping (cubeJ m) * hopping (cubeJ m)) * freeR (cubeJ m) s) x 0 =
      (hopping (cubeJ m) *ᵥ (hopping (cubeJ m) *ᵥ f)) x := by
    rw [mulVec_mulVec]
    rfl
  simp only [hh,hop_square f x,Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul,
    Matrix.one_apply] at he
  dsimp only
  rw [Complex.ofReal_add,Complex.ofReal_ofNat]
  change 6*f x + _ = (cubeJ m x 0 : ℂ) - _ - _ * f x at he
  unfold f at he
  by_cases hx : x = 0 <;> simp only [hx,↓reduceIte] at he ⊢ <;> linear_combination he

end Routes

end Kondo
