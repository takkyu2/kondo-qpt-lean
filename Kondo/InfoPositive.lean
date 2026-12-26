module

public import Kondo.InfoMat
public import Kondo.InfoGram

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Info

open Thermo

variable {V : Type} [Fintype V] {I : Type} [Fintype I] [DecidableEq I]
  {A B X Y : Op V} {U R C D : Matrix I I ℝ} {p q d α β m : I → ℝ} {w : I → I → ℝ}
  {a b u v t T : ℝ}

theorem joint_transpose (U R : Matrix I I ℝ) (d : I → ℝ) (i j : I) :
    jointMat U R d i j = jointMat R U d j i := by
  rw [jointMat_eq,jointMat_eq]
  exact sum_congr rfl fun x _ => by ring

theorem col_nonzero (hu : Uᵀ * U = 1) (i : I) : ∃ x, U x i ≠ 0 := by
  by_contra! hc
  have hh := column hu i i
  simp [hc] at hh

theorem joint_pos (hu : Uᵀ * U = 1) (hr : R * Rᵀ = 1) (hd : ∀ x, 0 < d x)
    (hq : ∀ j, 0 < q j) (he : gram U p = diagonal d*gram R q*diagonal d) (i : I) :
    0 < p i := by
  obtain ⟨x,hx⟩ := col_nonzero hu i
  have hs : 0 < ∑ j, (jointMat R U d j i)^2 := by
    rw [joint_col hr]
    exact sum_pos' (fun j _ => by positivity) ⟨x,mem_univ x,
      mul_pos (pow_pos (hd x) _) (sq_pos_of_ne_zero hx)⟩
  obtain ⟨j,hj⟩ : ∃ j, 0 < (jointMat R U d j i)^2 := by
    by_contra! hh
    exact hs.not_ge (sum_nonpos fun j _ => hh j)
  rw [← joint_row hu he]
  exact sum_pos' (fun k _ => mul_nonneg (hq k).le (sq_nonneg _))
    ⟨j,mem_univ j,mul_pos (hq j) (by rw [joint_transpose]; exact hj)⟩

end Info

end Kondo
