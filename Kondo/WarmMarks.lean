module

public import Kondo.WarmCross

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

theorem marks (hx : 0 < x) (hy : 0 < y) (hv : x/y = Real.exp v) (n : ℕ) :
    0 ≤ v*(x^(n+1)-y^(n+1)) := by
  rcases le_total 0 v with h|h
  · have hh : y ≤ x := (one_le_div hy).mp (hv ▸ Real.one_le_exp_iff.mpr h)
    exact mul_nonneg h (sub_nonneg.mpr (pow_le_pow_left₀ hy.le hh _))
  have hh : x ≤ y := (div_le_one hy).mp (hv ▸ Real.exp_le_one_iff.mpr h)
  exact mul_nonneg_of_nonpos_of_nonpos h (sub_nonpos.mpr (pow_le_pow_left₀ hx.le hh _))

theorem weigh {p q r : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) (h : r^2 ≤ p*q) (X Y : ℝ) :
    2*r*X*Y ≤ p*X^2 + q*Y^2 := by
  apply le_of_sq_le_sq _ (by positivity)
  linarith only [mul_le_mul_of_nonneg_right h (show 0 ≤ X^2*Y^2 by positivity),
    sq_nonneg (p*X^2-q*Y^2)]

theorem mark_bound (hx : 0 < x) (hy : 0 < y) (hv : x/y = Real.exp v) (n : ℕ)
    (X Y : ℝ) :
    2*(x^(n+1)+y^(n+1))*X*Y ≤ bridge x y n * X^2 +
      (v*(x^(n+1)-y^(n+1))+2/(n+1:ℝ)*(x^(n+1)+y^(n+1)))*Y^2 :=
  weigh (mul_nonneg (by positivity) (chain_nn hx hy n))
    (add_nonneg (marks hx hy hv n) (by positivity)) (price hx hy hv n) X Y

end Warm

end Kondo
