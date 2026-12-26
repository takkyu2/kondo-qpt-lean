module

public import Kondo.RouteShift
public import Kondo.RoutePerm
public import Kondo.RouteFlip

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

theorem neg_axis (q : ℝ) (a : Axis) (n : ℕ) : W q n (-E a) = W q n (E a) := by
  have he : flip a (E a) = -E a := by
    ext i
    by_cases h : i=a <;> simp [flip,h]
  rw [← he,reflection]

theorem axis_count (q : ℝ) (n : ℕ) (a b : Axis) : W q n (E a) = W q n (E b) := by
  have hh := perm_count (q:=q) (Equiv.swap a b) n (E a)
  rw [perm_E,Equiv.swap_apply_left] at hh
  exact hh.symm

theorem once (q : ℝ) (n : ℕ) :
    W q n (E 0) = (W q (n+1) 0 - q * W q n 0)/6 := by
  have he (a : Axis) : W q n (E a) = W q n (E 0) := axis_count _ _ _ _
  rw [iter,stepOp]
  simp only [zero_add,zero_sub,neg_axis,he,sum_const,card_univ,Axis,Fintype.card_fin,
    nsmul_eq_mul,Nat.cast_ofNat]
  ring

theorem twice (q : ℝ) (n : ℕ) (z : Z) (a : Axis) :
    W q n (z+E a) = W q n (z-E a) - z a * W q (n+1) z / (n+1:ℝ) := by
  rw [ibp,slope,mul_div_cancel_left₀ _ (by positivity)]
  ring

end Routes

end Kondo
