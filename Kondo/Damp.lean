module

public import Kondo.RealVec

@[expose] public section

noncomputable section

open Classical Matrix Finset
open MeasureTheory Filter Topology
open scoped Matrix ComplexConjugate ComplexOrder

namespace Kondo

open Resp

namespace Flow

variable {I V : Type} [Fintype I] [Fintype V]

theorem f_pos (T x : ℝ) : 0 ≤ fermi T x := by
  unfold fermi
  split_ifs <;> positivity

theorem f_le (T x : ℝ) : fermi T x ≤ 1 := by
  have h := f_pos T (-x)
  rw [fermi_reflect] at h
  exact sub_nonneg.mp h

/-- The square root reserves half the strip of imaginary time. -/
theorem strip {T v : ℝ} (ht : 0 ≤ T) (hv : 0 ≤ v) (hvT : 2 * v * T ≤ 1) (x : ℝ) :
    Real.sqrt (fermi T x) * Real.exp (v*x) ≤ 1 := by
  apply le_of_sq_le_sq _ zero_le_one
  rw [mul_pow, Real.sq_sqrt (f_pos _ _),sq (Real.exp _), ← Real.exp_add,one_pow]
  rcases le_or_gt x 0 with h|h
  · refine (mul_le_mul_of_nonneg_right (f_le T x) (Real.exp_pos _).le).trans ?_
    rw [one_mul,Real.exp_le_one_iff]
    exact add_nonpos (mul_nonpos_of_nonneg_of_nonpos hv h) (mul_nonpos_of_nonneg_of_nonpos hv h)
  rcases ht.eq_or_lt with hh|hh
  · simp [← hh,fermi,not_lt.mpr h.le,h.ne']
  rw [fermi,ite_eq_right hh.ne',inv_mul_le_iff₀ (by positivity),mul_one]
  have he : v*x + v*x ≤ x/T := by
    rw [le_div_iff₀ hh]
    nlinarith [mul_le_mul_of_nonneg_right hvT h.le]
  exact (Real.exp_le_exp.mpr he).trans (le_add_of_nonneg_left zero_le_one)

def damp (e y : V → ℝ) (v : ℝ) := fun j => Real.exp (-(v * e j)) * y j

theorem damp_cont (e y : V → ℝ) : Continuous (fun v => size (damp e y v)) := by
  apply size_cont
  intro j
  unfold damp
  fun_prop

end Flow

end Kondo
