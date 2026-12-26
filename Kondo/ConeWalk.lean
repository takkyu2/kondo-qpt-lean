module

public import Kondo.PhysLeg

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Pulse

open Choi Fold

variable {V : Type} [Fintype V] {o : V → ℕ} {J : V → V → ℝ}
  {A X Y : Op V} {g u a t r : ℝ}

/-- An unweighted step, including the option to stay at the same site. -/
def reach (J : V → V → ℝ) : Matrix V V ℕ :=
  Matrix.of fun i j => if i = j ∨ J i j ≠ 0 then 1 else 0

theorem reach_sym (hj : ∀ i j, J i j = J j i) (n : ℕ) (i j : V) :
    (reach J ^ n) i j = (reach J ^ n) j i := by
  have hh : (reach J)ᵀ = reach J := by
    ext p q
    simp only [reach,transpose_apply,of_apply,hj q p,eq_comm (a := q) (b := p)]
  exact (congrArg (fun X : Matrix V V ℕ => X j i)
    (show (reach J ^ n)ᵀ = reach J ^ n by rw [transpose_pow,hh]))

theorem reach_prev {i j k : V} {n : ℕ} (h : (reach J ^ (n+1)) i j = 0)
    (hk : k = j ∨ J k j ≠ 0) : (reach J ^ n) i k = 0 := by
  rw [pow_succ,Matrix.mul_apply] at h
  have he := (sum_eq_zero_iff_of_nonneg
    (fun x _ => Nat.zero_le ((reach J ^ n) i x * reach J x j))).mp h k (mem_univ _)
  simpa [reach,hk] using he

theorem reach_rows {z : ℝ} (hz : 0 ≤ z) (hr : ∀ i, ∑ j, (reach J i j : ℝ) ≤ z)
    (n : ℕ) (i : V) : (∑ j, ((reach J ^ n) i j : ℝ)) ≤ z^n := by
  induction n with
  | zero => simp [Matrix.one_apply]
  | succ n ih =>
    rw [pow_succ,pow_succ]
    simp only [Matrix.mul_apply,Nat.cast_sum,Nat.cast_mul]
    rw [sum_comm]
    simp only [← Finset.mul_sum]
    apply le_trans _ (mul_le_mul_of_nonneg_right ih hz)
    rw [Finset.sum_mul]
    exact sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hr j) (by positivity)

theorem reach_weight {z : ℝ} (hj : ∀ i j, J i j ≠ 0 → 1 ≤ |J i j|)
    (hz : ∀ i, ∑ j, |J i j| ≤ z) (i : V) : ∑ j, (reach J i j : ℝ) ≤ 1 + z := by
  calc
    _ ≤ ∑ j, ((if i = j then (1:ℝ) else 0) + |J i j|) := by
      refine sum_le_sum fun j _ => ?_
      by_cases hi : i = j
      · simp [reach,hi]
      by_cases h : J i j = 0
      · simp [reach,h,hi]
      simpa [reach,h,hi] using hj i j h
    _ ≤ _ := by simpa only [sum_add_distrib,sum_ite_eq,mem_univ,↓reduceIte] using
      (show (∑ j, ((if i = j then (1:ℝ) else 0) + |J i j|)) ≤ 1 + z by
        rw [sum_add_distrib];simpa using hz i)

end Pulse

end Kondo
