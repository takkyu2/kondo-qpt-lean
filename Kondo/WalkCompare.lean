module

public import Kondo.WalkTrace
public import Kondo.WalkKernel

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Diffusion

open Real Trinomial

variable {V : Type} [Fintype V] [DecidableEq V] {J K : V → V → ℝ} {η f v w : V → ℝ}
  {T B P X Y : Matrix V V ℝ} {o : V → ℕ} {ω : Op V →ₗ[ℝ] ℝ}
  {a g C D ε k e r s t c : ℝ} {n m L : ℕ} {i j : V}

theorem shift [Nonempty V] (hp : P ∈ doublyStochastic ℝ V)
    (ht : T ∈ doublyStochastic ℝ V) (he : ∀ i j, X i j - Y i j ≤ c) :
    trace (T*(X*P))/Fintype.card V - trace (T*(Y*P))/Fintype.card V ≤ c := by
  have hb : ∀ i j, (X*P) i j - (Y*P) i j ≤ c := by
    intro i j
    simp only [Matrix.mul_apply,← sum_sub_distrib,← sub_mul]
    refine (sum_le_sum (fun k _ => mul_le_mul_of_nonneg_right (he i k) (hp.1 k j))).trans_eq ?_
    rw [← Finset.mul_sum,sum_col_of_mem_doublyStochastic hp, mul_one]
  rw [← sub_div,div_le_iff₀ (by positivity),mul_comm,← nsmul_eq_mul,← card_univ,← sum_const]
  simp only [trace,diag_apply,← sum_sub_distrib]
  refine sum_le_sum fun i _ => ?_
  rw [Matrix.mul_apply,Matrix.mul_apply,← sum_sub_distrib]
  simp only [← mul_sub]
  refine (sum_le_sum (fun j _ => mul_le_mul_of_nonneg_left (hb j i) (ht.1 i j))).trans_eq ?_
  rw [← Finset.sum_mul,sum_row_of_mem_doublyStochastic ht,one_mul]

end Diffusion

end Kondo
