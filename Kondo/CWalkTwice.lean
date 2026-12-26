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

theorem even_pair (hn : 2*n < N) (hi : i ≤ n) (hj : j ≤ n) (a b : ℂ) :
    (∑ x : ZMod N, (a*(root x^2) ^ (n-i)) * conj (b*(root x^2) ^ (n-j))) =
      if i = j then (N:ℂ)*(a*conj b) else 0 := by
  have hh (x : ZMod N) : (a*(root x^2) ^ (n-i)) * conj (b*(root x^2) ^ (n-j)) =
      (a*conj b)*(root x ^ (2*(n-i)) * conj (root x ^ (2*(n-j)))) := by
    rw [map_mul,pow_mul,pow_mul]
    ring
  simp_rw [hh]
  rw [← Finset.mul_sum,Trinomial.ortho (by omega) (by omega)]
  split_ifs <;> first | omega | ring1

theorem even_diagonal (hn : 2*n < N) (f : ℕ → ℂ) :
    (∑ j : ZMod N, (∑ i ∈ range (n+1), f i*(root j^2) ^ (n-i)) *
        conj (∑ i ∈ range (n+1), f i*(root j^2) ^ (n-i))) =
    (N:ℂ)*∑ i ∈ range (n+1), f i * conj (f i) := by
  simp only [map_sum,Finset.sum_mul,Finset.mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun i hi => ?_
  rw [sum_comm]
  have h (j) (hj : j ∈ range (n+1)) :=
    even_pair hn (Nat.le_of_lt_succ (mem_range.mp hj)) (Nat.le_of_lt_succ (mem_range.mp hi))
      (f j) (f i)
  rw [sum_congr rfl h]
  simp only [sum_ite_eq',hi,↓reduceIte]

theorem even_expand (hn : 2*n < N) (a : ℂ) :
    (∑ j : ZMod N, ‖a+root j^2‖^(2*n)) =
      N * ∑ k ∈ range (n+1), (Trinomial.bin n k)^2*‖a‖^(2*k) := by
  let f := fun k => (n.choose k:ℂ)*a^k
  have h (j : ZMod N) : (a+root j^2)^n = ∑ i ∈ range (n+1), f i*(root j^2) ^ (n-i) := by
    rw [add_pow]
    exact sum_congr rfl fun i _ => by unfold f; ring
  have hc (b : ℂ) (i : ℕ) : (↑(‖b‖^(2*i)):ℂ) = b^i * conj (b^i) := by
    rw [mul_comm 2 i,pow_mul,← norm_pow,← Complex.normSq_eq_norm_sq,Complex.mul_conj]
  apply Complex.ofReal_injective
  simp only [Complex.ofReal_sum,Complex.ofReal_mul,Complex.ofReal_natCast,hc,h]
  rw [even_diagonal hn f]
  congr 1
  refine sum_congr rfl fun k _ => ?_
  simp only [f,Trinomial.bin,Complex.ofReal_pow,Complex.ofReal_natCast,map_mul,map_natCast]
  ring

end CWalk

end Kondo
