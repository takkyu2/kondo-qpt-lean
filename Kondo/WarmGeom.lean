module

public import Kondo.GroundScalar

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Warm

open Pulse

variable {V : Type} [Fintype V] {P : ℝ → Op V} {A B C D X Y N : Op V}
  {o : V → ℕ} {η : V → ℝ} {n m k : ℕ} {a b c d u v x y τ T : ℝ}

def chain (x y : ℝ) (n : ℕ) := ∑ k ∈ range (n+1), x^k*y^(n-k)
def bridge (x y : ℝ) (n : ℕ) := (x+y)/2*chain x y n

theorem chain_symm (x y : ℝ) (n : ℕ) : chain x y n = chain y x n := by
  unfold chain
  rw [← sum_range_reflect (fun k => x^k*y^(n-k)) (n+1)]
  refine sum_congr rfl fun k hk => ?_
  rw [mem_range] at hk
  rw [show n+1-1-k=n-k by omega,show n-(n-k)=k by omega,mul_comm]

theorem bridge_symm (x y : ℝ) (n : ℕ) : bridge x y n = bridge y x n := by
  rw [bridge,bridge,chain_symm,add_comm]

theorem chain_nn (hx : 0 < x) (hy : 0 < y) (n : ℕ) : 0 ≤ chain x y n :=
  sum_nonneg fun _ _ => by positivity

theorem chain_diff (x y : ℝ) (n : ℕ) :
    (x-y)*chain x y n = x^(n+1)-y^(n+1) := by
  rw [chain,← geom_sum₂_mul x y (n+1),mul_comm]
  simp

theorem log_step (_hx : 0 < x) (hy : 0 < y) (hv : x/y = Real.exp v) (h : y ≤ x) :
    2*(x-y) ≤ v*(x+y) := by
  have hp := (Real.one_le_exp_iff).mp (hv ▸ (one_le_div hy).mpr h)
  have hh := exp_gap hp
  rw [← hv] at hh
  field_simp at hh
  linarith only [hh]

end Warm

end Kondo
