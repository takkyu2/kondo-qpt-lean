module

public import Kondo.ReturnShell

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Trinomial

open Real

variable {n k : ℕ} {x y z : ℝ}

theorem sum_decay {m : ℕ} (hm : 1 < m) (hn : m ≤ n) :
    (∑ i ∈ Ico m n, √((back i - back (i+1))*(back i + back (i+1)))) ≤
    √2 * (drop m - drop n) := by
  refine (sum_le_sum (fun i hi => decay (hm.trans_le (mem_Ico.mp hi).1))).trans_eq ?_
  rw [← Finset.mul_sum]
  have ht := Finset.sum_Ico_sub drop hn
  simp only [Finset.sum_sub_distrib] at ht ⊢
  rw [← neg_sub (drop n),← ht,neg_sub]

end Trinomial

end Kondo
