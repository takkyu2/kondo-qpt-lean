module

public import Kondo.WalkCurve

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

variable {S : Finset V}

theorem split_avg (hp : T ∈ doublyStochastic ℝ V) (ht : ∀ j, T i j ≤ t)
    (hw : ∀ j, X j i ≤ 1/4) (hb : 0 ≤ c)
    (hl : ∀ j ∉ S, T i j ≠ 0 → X j i ≤ c) :
    (T*X) i i ≤ c+S.card*(t/4) := by
  have hh (j : V) : T i j*X j i ≤ T i j*c + (if j ∈ S then t/4 else 0) := by
    have hn := hp.1 i j
    by_cases he : j ∈ S
    · rw [ite_eq_left he]
      linarith only [mul_le_mul_of_nonneg_left (hw j) hn,ht j,mul_nonneg hn hb]
    rw [ite_eq_right he,add_zero]
    by_cases h : T i j = 0
    · simp [h]
    exact mul_le_mul_of_nonneg_left (hl j he h) hn
  rw [Matrix.mul_apply]
  refine (sum_le_sum fun j _ => hh j).trans_eq ?_
  rw [sum_add_distrib,← Finset.sum_mul,sum_row_of_mem_doublyStochastic hp,one_mul,
    ← sum_filter]
  simp [nsmul_eq_mul]

end Diffusion

end Kondo
