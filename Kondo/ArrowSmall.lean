module

public import Kondo.ArrowBase
public import Kondo.ArrowRow
public import Kondo.TrailPressure

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Arrows

open Pulse Mirror Growth

variable {V W : Type} [Fintype V] [Fintype W] {l r : W → V}
  {o : V → ℕ} {J K : V → V → ℝ} {η : V → ℝ} {σ : W → ℝ}
  {g u a t ε : ℝ} {f b c : V × V → ℝ}

theorem Small.row_le (hf : Small f) (hs : sparse J) (i : V) : row J f i ≤ 3 := by
  refine le_trans (sum_le_sum fun j _ => ?_) (hs i)
  rw [mul_pow]
  refine mul_le_of_le_one_right (sq_nonneg _) ?_
  rw [← sq_abs]
  nlinarith [hf (i,j),abs_nonneg (f (i,j))]

theorem Small.cost_le (hf : Small f) (hs : sparse J) : cost J f ≤ 3 * Fintype.card V := by
  refine le_trans (sum_le_sum fun i _ => hf.row_le hs i) ?_
  simp [mul_comm]

theorem Small.faint (hf : Small f) (hp : bipartite J η) (hs : sparse J) :
    Growth.faint (source J η f) := by
  intro i
  rw [source,abs_mul,abs_sign hp.1,one_mul]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  apply le_trans _ ((mul_le_mul_of_nonneg_right (hs i) (by norm_num : (0:ℝ) ≤ 1/300)).trans
    (by norm_num : (3:ℝ)*(1/300) ≤ 1/100))
  rw [Finset.sum_mul]
  refine sum_le_sum fun j _ => ?_
  rw [abs_mul,abs_of_nonneg (sq_nonneg _)]
  exact mul_le_mul_of_nonneg_left (hf _) (sq_nonneg _)

def debit (o : V → ℕ) (J : V → V → ℝ) (η : V → ℝ) (g u a : ℝ) (f : V × V → ℝ) :=
  (1/a^2) * cost J f / 4 - press o J g u a (source J η f)

end Arrows

end Kondo
