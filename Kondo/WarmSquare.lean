module

public import Kondo.WarmGeom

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

theorem split_step (hx : 0 < x) (hy : 0 < y) (hv : x/y = Real.exp v)
    (h : y ≤ x) (n : ℕ) :
    (x^(n+1)-y^(n+1))^2 ≤ bridge x y n*(v*(x^(n+1)-y^(n+1))) := by
  have hn := pow_le_pow_left₀ hy.le h (n+1)
  have hh := mul_le_mul_of_nonneg_right (log_step hx hy hv h) (chain_nn hx hy n)
  have he := chain_diff x y n
  unfold bridge
  linarith only [mul_le_mul_of_nonneg_right hh (sub_nonneg.mpr hn),
    congrArg (fun r : ℝ => r*(x^(n+1)-y^(n+1))) he]

theorem gap (hx : 0 < x) (hy : 0 < y) (hv : x/y = Real.exp v) (n : ℕ) :
    (x^(n+1)-y^(n+1))^2 ≤ bridge x y n*(v*(x^(n+1)-y^(n+1))) := by
  rcases le_total y x with h|h
  · exact split_step hx hy hv h n
  have he : y/x = Real.exp (-v) := by rw [Real.exp_neg,← hv,inv_div]
  have hh := split_step hy hx he h n
  rw [bridge_symm] at hh
  linarith only [hh]

end Warm

end Kondo
