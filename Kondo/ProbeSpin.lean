module

public import Kondo.ProbeRoot
public import Kondo.ProbeGate

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Probe

open Kondo.Flow Polymer

variable {V I : Type} [Fintype V] {A B C D S X P H' : Op V}
  {a b t d k q : ℝ} {ω : Op V →ₗ[ℝ] ℝ}

open Readout

theorem value_le (f : V → ℝ) (x : Config V) : |value f x| ≤ ∑ i, |f i| := by
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => ?_)
  rw [abs_mul]
  apply mul_le_of_le_one_right (abs_nonneg _)
  unfold spinVal Fold.zval Fold.num
  split <;> norm_num

def device (f : V → ℝ) (t : ℝ) (ht : 0 ≤ t) (h : t * ∑ i, |f i| ≤ 1) : Gate V where
  C := root t (value f)
  S := t • M f
  left := by simp [root]
  right := by simp
  unit := by
    rw [diag_M]
    refine root_sq fun x => ?_
    rw [abs_mul,abs_of_nonneg ht]
    exact (mul_le_mul_of_nonneg_left (value_le f x) ht).trans h

variable {f r : V → ℝ} {ht : 0 ≤ t} {h : t * ∑ i, |f i| ≤ 1}

theorem stays (hx : Commute (M f) X) : (device f t ht h).fixes X := by
  refine ⟨?_,hx.smul_left t⟩
  rw [diag_M] at hx
  exact diag_fix hx (fun z => Real.sqrt (1-(t*z)^2))

theorem spins (f r : V → ℝ) : Commute (M f) (M r) := by
  rw [diag_M,diag_M]
  show _ * _ = _ * _
  simp only [diagonal_mul_diagonal,mul_comm]

theorem cap_M (hk : ∑ i, |f i| ≤ k) : Cap (M f) k := by
  rw [diag_M]
  exact diag_cap ((sum_nonneg fun _ _ => abs_nonneg _).trans hk) (fun x => (value_le f x).trans hk)

theorem device_cap (hk : ∑ i, |f i| ≤ k) (htk : t*k ≤ 1) :
    Cap ((device f t ht h).C - 1) (t^2*k^2) :=
  root_small ht (fun x => (value_le f x).trans hk) htk

end Probe

end Kondo
