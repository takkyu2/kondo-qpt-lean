module

public import Kondo.GasLogBase

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Polymer

open Kondo.Flow

variable {V : Type} [Fintype V] {M P D Y : Op V} {a b t : ℝ}

theorem log_slope_mono (L : Levels M) (R : Levels P) (h : Below (exp M) (exp P))
    (v : Config V → ℝ) (ht : t ∈ Set.Ioo (0:ℝ) 1) :
    spectral L (fun x => logSlope x t) v ≤ spectral R (fun x => logSlope x t) v := by
  let u := R.U *ᵥ (fun i => axis R v i / denom (R.e i) t)
  have ht' : t ∈ Set.Icc (0:ℝ) 1 := ⟨ht.1.le,ht.2.le⟩
  apply le_of_mul_le_mul_left _ ht.1
  calc
    _ ≤ quadratic M t u v := by
      rw [quadratic_eq L _ _ ht']
      exact le_add_of_nonneg_right (sum_nonneg fun i _ =>
        mul_nonneg (denom_pos _ ht').le (sq_nonneg _))
    _ ≤ quadratic P t u v := add_le_add (mul_le_mul_of_nonneg_left
      (sub_le_sub (h u) le_rfl) ht.1.le) le_rfl
    _ = _ := by rw [quadratic_eq R _ _ ht']; simp [u,axis_back]

theorem spectral_deriv (L : Levels M) (v : Config V → ℝ) (ht : t ∈ Set.Icc (0:ℝ) 1) :
    HasDerivAt (fun s => spectral L (fun x => Real.log (denom x s)) v)
      (spectral L (fun x => logSlope x t) v) t :=
  HasDerivAt.fun_sum (u := univ) (fun i _ =>
    (log_deriv (L.e i) ht).mul_const ((axis L v i)^2))

theorem log_order (hM : Mᵀ = M) (hP : Pᵀ = P) (h : Below (exp M) (exp P)) : Below M P := by
  obtain ⟨L⟩ := Levels.exists_of_symm hM
  obtain ⟨R⟩ := Levels.exists_of_symm hP
  intro v
  let f := fun s => spectral R (fun x => Real.log (denom x s)) v -
    spectral L (fun x => Real.log (denom x s)) v
  have hd (s : ℝ) (hs : s ∈ Set.Icc (0:ℝ) 1) :=
    (spectral_deriv R v hs).sub (spectral_deriv L v hs)
  have hm : MonotoneOn f (Set.Icc (0:ℝ) 1) := by
    apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc _ _)
      (fun s hs => (hd s hs).continuousAt.continuousWithinAt)
      (fun s hs => (hd s (interior_subset hs)).hasDerivWithinAt)
    intro s hs
    rw [interior_Icc] at hs
    exact sub_nonneg.mpr (log_slope_mono L R h v hs)
  have hh := hm (Set.left_mem_Icc.mpr zero_le_one) (Set.right_mem_Icc.mpr zero_le_one)
    zero_le_one
  rw [axis_form L _ L.rep_self,axis_form R _ R.rep_self]
  simpa [f,spectral,denom] using hh

end Polymer

end Kondo
