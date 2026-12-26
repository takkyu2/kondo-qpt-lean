module

public import Kondo.CoilCode

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Coil

open Real DOS Reverse Bloch Radial
open scoped ComplexConjugate

variable {N n m p q L : ℕ} [NeZero N] {h s d : ℝ} {u a : ℂ}

variable {b : ℕ → ℝ} {f : ℕ → ℕ} {x y r t : ℕ} {R : ℝ}

theorem initialA (h : Start b f) (hc : square f x y) :
    x/1000000 ≤ bill b feeA 160 ∧ bill b feeA 160 ≤ y/1000000 := by
  have hh : (x:ℝ)*36^160*24 ≤ (Reverse.weighted (evenCode f) 36 160:ℝ)*1000000 ∧
      (Reverse.weighted (evenCode f) 36 160:ℝ)*1000000 ≤ y*36^160*24 := by
    unfold square at hc
    exact_mod_cast hc
  rw [h.even,div_div,div_le_div_iff₀ (by norm_num) (by positivity),
    div_le_div_iff₀ (by positivity) (by norm_num)]
  simpa only [mul_assoc] using hh

theorem initialB (h : Start b f) (hc : cover f x y r t) :
    x/1000000 ≤ bill b feeB 160 ∧ bill b feeB 160 ≤ y/1000000 ∧
    (∑ n ∈ range 160, b n) ≤ r/1000 ∧ t/1000 ≤ ∑ n ∈ range 160, conv b n := by
  have hh : (x:ℝ)*36^160*432 ≤ (Reverse.weighted (oddCode f) 36 160:ℝ)*1000000 ∧
      (Reverse.weighted (oddCode f) 36 160:ℝ)*1000000 ≤ y*36^160*432 ∧
      (Reverse.weighted f 9 160:ℝ)*1000 ≤ r*9^160 ∧
      (t:ℝ)*9^160 ≤ (Reverse.weighted (pairSum f) 9 160:ℝ)*1000 := by
    unfold cover at hc
    exact_mod_cast hc
  rw [h.odd,div_div,h.mass,h.mass2]
  refine ⟨?_,?_,?_,?_⟩ <;> rw [div_le_div_iff₀ (by positivity) (by positivity)]
  · simpa only [mul_assoc] using hh.1
  · simpa only [mul_assoc] using hh.2.1
  · exact hh.2.2.1
  · exact hh.2.2.2

end Coil

end Kondo
