module

public import Kondo.Damp
public import Kondo.FlowFTC

@[expose] public section

noncomputable section

open Classical Matrix Finset
open MeasureTheory Filter Topology
open scoped Matrix ComplexConjugate ComplexOrder

namespace Kondo

open Resp

namespace Flow

variable {I V : Type} [Fintype I] [Fintype V]

def gate (T : ℝ) (ν x : I → ℝ) := fun i => Real.sqrt (fermi T (ν i)) * x i

def wave (T : ℝ) (ν : I → ℝ) (e : V → ℝ) (C : Matrix I V ℝ) (y : V → ℝ)
    (v : ℝ) := fun i =>
  Real.sqrt (fermi T (ν i)) * Real.exp (v*ν i) * (C *ᵥ damp e y v) i

omit [Fintype I] in
theorem wave_zero (T : ℝ) (ν : I → ℝ) (e : V → ℝ) (C : Matrix I V ℝ) (y : V → ℝ) :
    wave T ν e C y 0 = gate T ν (C *ᵥ y) := by
  ext i
  have he : damp e y 0 = y := by ext j; simp [damp]
  simp [wave,he,gate]

theorem wave_le {v T : ℝ} (ht : 0 ≤ T) (hv : 0 ≤ v) (hvT : 2 * v * T ≤ 1)
    (ν : I → ℝ) (e : V → ℝ) (C : Matrix I V ℝ) (y : V → ℝ) :
    size (wave T ν e C y v) ≤ size (C *ᵥ damp e y v) := by
  apply contract
  intro i
  rw [wave,abs_mul,abs_of_nonneg (by positivity :
    0 ≤ Real.sqrt (fermi T (ν i)) * Real.exp (v*ν i))]
  exact mul_le_of_le_one_left (abs_nonneg _) (strip ht hv hvT _)

omit [Fintype I] in
theorem wave_eq (T : ℝ) (ν : I → ℝ) (e : V → ℝ) (C : Matrix I V ℝ)
    (y : V → ℝ) (v : ℝ) (i : I) :
    wave T ν e C y v i =
      ∑ j, Real.exp (v*(ν i-e j)) * (Real.sqrt (fermi T (ν i)) * C i j * y j) := by
  unfold wave mulVec dotProduct damp
  rw [Finset.mul_sum]
  apply sum_congr rfl
  intro j _
  rw [mul_sub,sub_eq_add_neg,Real.exp_add]
  ring

omit [Fintype I] in
theorem wave_cont (T : ℝ) (ν : I → ℝ) (e : V → ℝ) (C : Matrix I V ℝ)
    (y : V → ℝ) (i : I) : Continuous (fun v => wave T ν e C y v i) := by
  simp_rw [wave_eq]
  fun_prop

omit [Fintype I] in
theorem wave_d {ν : I → ℝ} {e : V → ℝ} {C W : Matrix I V ℝ}
    (he : ∀ i j, W i j = (ν i - e j) * C i j)
    (T : ℝ) (y : V → ℝ) (v : ℝ) (i : I) :
    HasDerivAt (fun s => wave T ν e C y s i) (wave T ν e W y v i) v := by
  simp_rw [wave_eq]
  apply HasDerivAt.fun_sum
  intro j _
  have h := ((hasDerivAt_id' v).mul_const (ν i - e j)).exp.mul_const
    (Real.sqrt (fermi T (ν i)) * C i j * y j)
  convert h using 1
  rw [he]
  ring

end Flow

end Kondo
