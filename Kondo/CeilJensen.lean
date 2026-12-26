module

public import Kondo.CeilSpin

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Gas

open Kondo.Flow

variable {I : Type} [Fintype I] [DecidableEq I] {P Q : Matrix I I ℝ}
  {α β : ℝ} {f : I → ℝ}

omit [DecidableEq I] in
theorem weighted_cs (hf : ∀ i, 0 ≤ f i) (g : I → ℝ) :
    (∑ i, f i * g i)^2 ≤ (∑ i, f i) * ∑ i, f i * (g i)^2 := by
  have h := sum_mul_sq_le_sq_mul_sq univ (fun i => Real.sqrt (f i))
    (fun i => Real.sqrt (f i) * g i)
  simpa only [← mul_assoc,← sq,Real.sq_sqrt (hf _),mul_pow] using h

omit [DecidableEq I] in
theorem mix_rows (hn : ∀ i j, 0 ≤ P i j) (hr : ∀ i, ∑ j, P i j ≤ 2)
    (hb : 0 ≤ β) (hq : ∀ i, ∑ j, (Q i j)^2 ≤ β) (i : I) :
    ∑ j, ((P*Q) i j)^2 ≤ 4*β := by
  calc
    _ ≤ ∑ j, 2*(∑ k, P i k * Q k j^2) := by
      refine sum_le_sum fun j _ => ?_
      rw [Matrix.mul_apply]
      exact (weighted_cs (hn i) (fun k => Q k j)).trans
        (mul_le_mul_of_nonneg_right (hr i) (sum_nonneg fun _ _ =>
          mul_nonneg (hn _ _) (sq_nonneg _)))
    _ = 2*∑ k, P i k * ∑ j, Q k j^2 := by
      rw [← Finset.mul_sum,sum_comm]
      simp only [Finset.mul_sum]
    _ ≤ 2*((∑ k, P i k)*β) := by
      rw [Finset.sum_mul]
      exact mul_le_mul_of_nonneg_left (sum_le_sum fun k _ =>
        mul_le_mul_of_nonneg_left (hq k) (hn i k)) (by norm_num)
    _ ≤ _ := by linarith only [mul_le_mul_of_nonneg_right (hr i) hb]

end Gas

end Kondo
