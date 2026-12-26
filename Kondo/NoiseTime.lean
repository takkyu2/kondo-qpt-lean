module

public import Kondo.NoiseTri

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Noise

open Kondo.Flow

open Kondo.Wick Real

variable {n : ℕ} {dt T e α : ℝ} {i j : Fin n}

/-- Increments of an increasing exponential realize the decaying part
of the imaginary-time covariance in a finite Euclidean space. -/
def scale (α : ℝ) (k : ℕ) := if k = 0 then 0 else exp (2*((k:ℝ)-1)*α)

theorem step_nn (ha : 0 ≤ α) (k : ℕ) : 0 ≤ scale α (k+1)-scale α k := by
  rw [scale,ite_eq_right (Nat.succ_ne_zero k),scale]
  by_cases h : k = 0
  · rw [ite_eq_left h,sub_zero]
    exact (exp_pos _).le
  rw [ite_eq_right h,sub_nonneg,Real.exp_le_exp]
  push_cast
  nlinarith

def timeVec (α : ℝ) (i : Fin n) (k : Fin n) : ℝ :=
  if k.val ≤ i.val then exp (-(i.val:ℝ)*α) * √(scale α (k.val+1)-scale α k.val) else 0

theorem time_dot (ha : 0 ≤ α) (h : j.val ≤ i.val) :
    timeVec α i ⬝ᵥ timeVec α j = exp (((j.val:ℝ)-i.val)*α) := by
  let f (k : ℕ) := if k ≤ j.val then scale α (k+1)-scale α k else 0
  have he : ∑ k : Fin n, f k.val = exp (2*j.val*α) := by
    rw [Fin.sum_univ_eq_sum_range,← sum_range_add_sum_Ico f j.isLt]
    rw [sum_eq_zero (s := Ico (j.val+1) n) (f := f) (by
      intro k hk
      simp only [mem_Ico] at hk
      exact ite_eq_right (by omega)),add_zero]
    rw [sum_congr rfl (g := fun k => scale α (k+1)-scale α k) (by
      intro k hk
      have hv := mem_range.mp hk
      exact ite_eq_left (by omega)),sum_range_sub]
    simp [scale]
  let z := exp (-(i.val:ℝ)*α) * exp (-(j.val:ℝ)*α)
  have hv (k : Fin n) : timeVec α i k * timeVec α j k = z*f k.val := by
    by_cases hk : k.val ≤ j.val
    · rw [timeVec,timeVec,ite_eq_left hk,ite_eq_left (hk.trans h),mul_mul_mul_comm,← sq,
        Real.sq_sqrt (step_nn ha _)]
      simp [f,hk,z]
    simp [f,hk,timeVec]
  rw [dotProduct,sum_congr rfl (fun k _ => hv k),← Finset.mul_sum,he]
  unfold z
  rw [← Real.exp_add,← Real.exp_add]
  congr 1
  ring

theorem time_size (ha : 0 ≤ α) (i : Fin n) : size (timeVec α i) ≤ 1 := by
  apply le_of_sq_le_sq _ zero_le_one
  rw [← dot_sq,time_dot ha le_rfl]
  simp

end Noise

end Kondo
