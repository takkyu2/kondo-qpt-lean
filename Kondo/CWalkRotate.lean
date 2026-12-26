module

public import Kondo.ReturnHoney
public import Kondo.RevCentral
public import Kondo.CubicRows

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace CWalk

open DOS Kondo.Cubic Real Reverse
open scoped ComplexConjugate

variable {m n l i j r N : ℕ} {s d g : ℝ}

variable [NeZero N]

theorem rotate_term (z : ℂ) (hn : 2*n < N) (hi : i ≤ n) :
    (∑ j : ZMod N, (root j^2*z)^i * (conj (root j^2*z))^(n-i)) =
      if i = n-i then (N:ℂ) * (z^i * conj (z^i)) else 0 := by
  have h (j : ZMod N) :
      (root j^2*z)^i * (conj (root j^2*z))^(n-i) =
        (z^i * conj (z^(n-i))) * ((root j)^(2*i) * conj (root j^(2*(n-i)))) := by
    rw [← map_pow,mul_pow,mul_pow,map_mul,pow_mul,pow_mul]
    ring
  simp_rw [h]
  rw [← Finset.mul_sum,Trinomial.ortho (by omega) (by omega)]
  split_ifs with h1 h2 h2
  · rw [← h2]; ring
  · omega
  · omega
  ring

theorem rotate (z : ℂ) (hn : 2*n < N) :
    (∑ j : ZMod N, (root j^2*z+conj (root j^2*z))^n) =
      ∑ i ∈ range (n+1), (if i = n-i then
        (N:ℂ) * (z^i * conj (z^i)) else 0) * n.choose i := by
  simp only [add_pow]
  rw [sum_comm]
  refine sum_congr rfl fun i hi => ?_
  rw [← Finset.sum_mul,rotate_term z hn (by rw [mem_range] at hi; omega)]

end CWalk

end Kondo
