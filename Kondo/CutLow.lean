module

public import Kondo.SpecTail

@[expose] public section

noncomputable section

open Classical Matrix Finset
open MeasureTheory Filter Topology
open scoped Matrix ComplexConjugate ComplexOrder

namespace Kondo

open Resp

namespace Levels

variable {I : Type} [Fintype I] [DecidableEq I] {A : Matrix I I ℝ}
  (L : Levels A) {V : Type} (w : Weights I)

variable [Nonempty I] {T d : ℝ}

omit [Nonempty I] in
theorem low_transition (hd : 0 < d) (ht : 0 ≤ T) (htd : T ≤ d/2)
    (X Y : V → Matrix I I ℝ) (i j : V) (t : I × I) :
    |L.amp w (X i) t * L.amp w (Y j) t * (fermi T (L.freq t) - cutF d (L.freq t))| ≤
      d^2/2 * (‖(L.R d * L.cols w X) t i‖ * ‖(L.R d * L.cols w Y) t j‖) := by
  rw [abs_mul,abs_mul,R_len,R_len]
  apply (mul_le_mul_of_nonneg_left (sharp_cut_error hd ht htd _)
    (mul_nonneg (abs_nonneg _) (abs_nonneg _))).trans_eq
  rw [mul_mul_mul_comm ‖_‖ _ ‖_‖ _,← sq,pole_sq]
  field_simp

theorem cut_low (hd : 0 < d) (ht : 0 ≤ T) (htd : T ≤ d/2)
    (X Y : V → Matrix I I ℝ) (i j : V) :
    let p := L.eqm T
    |L.equilibrium T ((X i)ᵀ * Y j) -
        (L.avg p (anti (X i)ᵀ (Y j)) / 2 + tails d (L.chi p (X i) (Y j)))| ≤
      d^2/2 * (len ((L.R d * L.cols p X).col i) * len ((L.R d * L.cols p Y).col j)) := by
  intro p
  rw [← L.equal_time,L.chi_cut _ hd,← sum_sub_distrib]
  apply (abs_sum_le_sum_abs _ _).trans
  apply le_trans _ (mul_le_mul_of_nonneg_left (cauchy _ _) (by positivity : 0 ≤ d^2/2))
  rw [Finset.mul_sum]
  apply sum_le_sum
  intro t _
  rw [← mul_sub]
  exact L.low_transition p hd ht htd X Y i j t

end Levels

end Kondo
