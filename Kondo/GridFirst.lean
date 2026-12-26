module

public import Kondo.GridPoly
public import Kondo.GridNear

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Grid

open Kondo.Cubic DOS Real
open scoped ComplexConjugate

variable {m n i j l N : ℕ} {x y z a b d : ℝ}

open Routes
attribute [local irreducible] atoms table cells

theorem three_loss (k : Cube m) :
    (loss (k 0) 1 + loss (k 1) 1 + loss (k 2) 1)/3 = 1 - γ k := by
  simp only [loss,cosN_one,gamma_eq]
  ring

theorem dispersion (k : Cube m) :
    2.679*(1-γ k) - 10.8*(1-γ k)^2 ≤ 1-profile k := by
  have ht := sum_le_sum (s := table) fun e _ =>
    mul_le_mul_of_nonneg_left (shape_estimate k e.1) (val_pos e)
  rw [profile_loss,polynomial_sum] at ht
  have hb := (polynomial_min (loss_nonneg _ _) (loss_nonneg _ _) (loss_nonneg _ _)).trans ht
  rw [three_loss] at hb
  exact (mul_le_mul_iff_right₀ (by norm_num : (0:ℝ)<59105652)).mp hb

theorem nearest (k : Cube m) : 0.816*(1-γ k) ≤ 1-profile k := by
  let s : Finset Entry := {((1,0,0),8045526),((0,1,0),8045526),((0,0,1),8045526)}
  have hs : s ⊆ table := by
    intro x hx
    simp only [s,mem_insert,mem_singleton] at hx
    rcases hx with rfl|rfl|rfl <;> rw [table,List.mem_toFinset] <;> decide +kernel
  have hh := sum_le_sum_of_subset_of_nonneg (f := fun e : Entry => val e * (1-shape k e.1))
    hs (fun e _ _ => mul_nonneg (val_pos e) (sub_nonneg.mpr (shape_le _ _)))
  rw [profile_loss] at hh
  simp [s,val,shape,faces,mult] at hh
  have ht := le_of_abs_le (gamma_abs k)
  rw [gamma_eq] at ht ⊢
  linarith only [hh,ht]

end Grid

end Kondo
