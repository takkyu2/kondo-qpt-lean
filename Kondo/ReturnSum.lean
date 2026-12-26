module

public import Kondo.ReturnStep

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Trinomial

open Real

variable {n k : ℕ} {x y z : ℝ}

theorem paths_zero (h : n < k) : paths n k = 0 := by simp [paths,zero h]

theorem extend (h : n+1 ≤ k) : ∑ i ∈ range k, paths n i = loops n := by
  exact (Finset.sum_subset (range_mono h) (fun i _ hi =>
    paths_zero (by rw [mem_range] at hi; omega))).symm

theorem loop_rec (n : ℕ) :
    (n+2:ℝ)^2*loops (n+2) - (10*(n+2:ℝ)*(n+1)+3)*loops (n+1) +
      9*(n+1:ℝ)^2*loops n = 0 := by
  have ht := sum_congr (s₁ := range (n+3)) rfl fun k _ => telescope n k
  rw [Finset.sum_range_sub,show boundary (n+2) (n+3)=0 by
    rw [boundary,paths_zero (by omega : n+2 < n+3),mul_zero],
    show boundary (n+2) 0=0 by simp [boundary],sub_zero] at ht
  rw [← Finset.mul_sum,sum_add_distrib,sum_sub_distrib,← Finset.mul_sum,
    ← Finset.mul_sum,← Finset.mul_sum,extend (by omega : n+2+1 ≤ n+3),
    extend (by omega : n+1+1 ≤ n+3),extend (by omega : n+1 ≤ n+3)] at ht
  exact (mul_eq_zero.mp ht).resolve_left (by positivity)

theorem back_rec (n : ℕ) :
    9*(n+2:ℝ)^2*back (n+2) - (10*(n+2:ℝ)*(n+1)+3)*back (n+1) +
      (n+1:ℝ)^2*back n = 0 := by
  simp only [back,pow_succ]
  field_simp
  linarith only [loop_rec n]

end Trinomial

end Kondo
