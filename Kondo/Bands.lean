module

public import Kondo.FlowBound

@[expose] public section

noncomputable section

open Classical Matrix Finset
open MeasureTheory Filter Topology
open scoped Matrix ComplexConjugate ComplexOrder

namespace Kondo

open Resp

namespace Flow

variable {I V : Type} [Fintype I] [Fintype V]

def band (e y : V → ℝ) := fun j => fermi 0 (-(e j)) * y j

def hi (d : ℝ) (e y : V → ℝ) := fun j => if d < e j then y j else 0

def cost (b d m : ℝ) (e y : V → ℝ) :=
  size (band e y - hi d e y) + (size (damp e (hi d e y) b) +
    m * ∫ v in (0:ℝ)..b, size (damp e (hi d e y) v))

omit [Fintype V] in
theorem band_sum (e y : V → ℝ) : band e y + band (-e) y = y := by
  ext j
  simp only [Pi.add_apply,band,Pi.neg_apply,neg_neg,fermi_reflect]
  ring

omit [Fintype I] in
theorem gate_add (T : ℝ) (ν x y : I → ℝ) :
    gate T ν (x+y) = gate T ν x + gate T ν y := by
  ext i
  simp [gate,mul_add]

theorem gate_le (T : ℝ) (ν x : I → ℝ) : size (gate T ν x) ≤ size x := by
  apply contract
  intro i
  rw [gate,abs_mul,abs_of_nonneg (Real.sqrt_nonneg _)]
  apply mul_le_of_le_one_left (abs_nonneg _)
  exact Real.sqrt_le_one.mpr (f_le _ _)

theorem gate_pair (T : ℝ) (ν x : I → ℝ) :
    size (gate T ν x) + size (gate T (-ν) x) ≤ Real.sqrt 2 * size x := by
  apply le_of_sq_le_sq _ (mul_nonneg (by positivity) (nonneg _))
  have h : size (gate T ν x)^2 + size (gate T (-ν) x)^2 = size x^2 := by
    rw [size_sq,size_sq,size_sq,← sum_add_distrib]
    apply sum_congr rfl
    intro i _
    simp only [gate,Pi.neg_apply,mul_pow,Real.sq_sqrt (f_pos _ _)]
    rw [fermi_reflect]
    ring
  rw [mul_pow,Real.sq_sqrt zero_le_two]
  nlinarith [sq_nonneg (size (gate T ν x) - size (gate T (-ν) x))]

theorem band_le {ν : I → ℝ} {e : V → ℝ} {C W : Matrix I V ℝ} {T b m : ℝ}
    (he : ∀ i j, W i j = (ν i - e j) * C i j)
    (hc : ∀ y, size (C *ᵥ y) ≤ size y)
    (hw : ∀ y, size (W *ᵥ y) ≤ m * size y)
    (ht : 0 ≤ T) (hb : 0 ≤ b) (hbt : 2*b*T ≤ 1) (d : ℝ) (y : V → ℝ) :
    size (gate T ν (C *ᵥ band e y)) ≤ cost b d m e y := by
  unfold cost
  have h := flow he hc hw ht hb hbt (hi d e y)
  calc
    _ = size (gate T ν (C *ᵥ (band e y - hi d e y)) +
        gate T ν (C *ᵥ hi d e y)) := by
      rw [← gate_add,← mulVec_add,sub_add_cancel]
    _ ≤ _ := (size_add _ _).trans (add_le_add ((gate_le _ _ _).trans (hc _)) h)

end Flow

end Kondo
