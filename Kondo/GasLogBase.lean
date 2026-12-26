module

public import Kondo.GasChart

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Polymer

open Kondo.Flow

variable {V : Type} [Fintype V] {M P D Y : Op V} {a b t : ℝ}

def denom (x t : ℝ) := 1 + t * (Real.exp x - 1)

def logSlope (x t : ℝ) := (Real.exp x - 1) / denom x t

theorem denom_pos (x : ℝ) (ht : t ∈ Set.Icc (0:ℝ) 1) : 0 < denom x t := by
  unfold denom
  rcases ht.1.eq_or_lt with h|h
  · simp [← h]
  · linarith [ht.2,mul_pos h (Real.exp_pos x)]

theorem log_deriv (x : ℝ) (ht : t ∈ Set.Icc (0:ℝ) 1) :
    HasDerivAt (fun s => Real.log (denom x s)) (logSlope x t) t := by
  have h := (((hasDerivAt_id' t).mul_const (Real.exp x - 1)).const_add 1)
  rw [one_mul] at h
  exact h.log (denom_pos x ht).ne'

theorem log_square (x u v : ℝ) (ht : t ∈ Set.Icc (0:ℝ) 1) :
    t*(Real.exp x * u^2 - u^2) + (u-v)^2 = t * (logSlope x t * v^2) +
      denom x t * (u - v / denom x t)^2 := by
  have h := (denom_pos x ht).ne'
  rw [logSlope]
  field_simp
  unfold denom
  ring

def quadratic (M : Op V) (t : ℝ) (u v : Config V → ℝ) :=
  t * (u ⬝ᵥ exp M *ᵥ u - u ⬝ᵥ u) + (u-v) ⬝ᵥ (u-v)

def spectral (L : Levels M) (f : ℝ → ℝ) (v : Config V → ℝ) :=
  ∑ i, f (L.e i) * (axis L v i)^2

theorem quadratic_eq (L : Levels M) (u v : Config V → ℝ) (ht : t ∈ Set.Icc (0:ℝ) 1) :
    quadratic M t u v = t * spectral L (fun x => logSlope x t) v +
      ∑ i, denom (L.e i) t * (axis L u i - axis L v i / denom (L.e i) t)^2 := by
  rw [quadratic,axis_form L _ (rep_exponential L),axis_dot L u u,axis_dot L (u-v) (u-v)]
  have ha : axis L (u-v) = axis L u - axis L v := by simp [axis,mulVec_sub]
  simp only [ha,dotProduct]
  rw [spectral,← sum_sub_distrib,Finset.mul_sum,← sum_add_distrib,Finset.mul_sum,← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  simp only [Pi.sub_apply,← sq]
  exact log_square _ _ _ ht

end Polymer

end Kondo
