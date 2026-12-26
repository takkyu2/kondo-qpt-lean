module

public import Kondo.WarmSquare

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

theorem four {r s : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hr : 0 ≤ r) (hs : 0 ≤ s)
    (h : a*b = r*s) : 4*a*b ≤ (a+b)*(r+s) := by
  have h1 : 4*a*b ≤ (a+b)^2 := by linarith only [sq_nonneg (a-b)]
  have h2 : 4*a*b ≤ (r+s)^2 := by linarith only [h,sq_nonneg (r-s)]
  apply le_of_sq_le_sq _ (by positivity)
  rw [sq, mul_pow]
  exact mul_le_mul h1 h2 (by positivity) (sq_nonneg _)

theorem rim (hx : 0 < x) (hy : 0 < y) (n : ℕ) :
    4*x^(n+1)*y^(n+1) ≤ bridge x y n * (2/(n+1:ℝ) * (x^(n+1)+y^(n+1))) := by
  have hp (k : ℕ) (hk : k ∈ range (n+1)) :
      4*x^(n+1)*y^(n+1) ≤ (x^(n+1)+y^(n+1))*
        (y*(x^k*y^(n-k)) + x*(y^k*x^(n-k))) := by
    apply four <;> try positivity
    rw [mem_range] at hk
    conv_lhs =>
      rw [show n+1=k+(n-k)+1 by omega,pow_succ,pow_succ y,pow_add,pow_add]
    ring
  have hh := sum_le_sum hp
  rw [sum_const,card_range,nsmul_eq_mul,← Finset.mul_sum,sum_add_distrib,
    ← Finset.mul_sum,← Finset.mul_sum,← chain,← chain,chain_symm y x] at hh
  push_cast at hh
  unfold bridge
  field_simp
  linarith only [hh]

theorem price (hx : 0 < x) (hy : 0 < y) (hv : x/y = Real.exp v) (n : ℕ) :
    (x^(n+1)+y^(n+1))^2 ≤ bridge x y n *
      (v*(x^(n+1)-y^(n+1))+2/(n+1:ℝ)*(x^(n+1)+y^(n+1))) := by
  linarith only [rim hx hy n,gap hx hy hv n]

end Warm

end Kondo
