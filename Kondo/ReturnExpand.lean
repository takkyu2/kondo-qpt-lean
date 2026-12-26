module

public import Kondo.ReturnRoot

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Trinomial

open Real

variable {n k : ℕ} {x y z : ℝ}

open DOS
open scoped ComplexConjugate

variable {L N : ℕ} [NeZero N]

theorem diagonal_sum (hn : n < N) (f : ℕ → ℂ) :
    (∑ j : ZMod N, (∑ i ∈ range (n+1), f i*root j ^ (n-i)) *
        conj (∑ i ∈ range (n+1), f i*root j ^ (n-i))) =
    (N:ℂ)*∑ i ∈ range (n+1), f i * conj (f i) := by
  simp only [map_sum,Finset.sum_mul,Finset.mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun i hi => ?_
  rw [sum_comm]
  have h (j) (hj : j ∈ range (n+1)) :=
    pairing hn (Nat.le_of_lt_succ (mem_range.mp hj)) (Nat.le_of_lt_succ (mem_range.mp hi))
      (f j) (f i)
  rw [sum_congr rfl h]
  simp only [sum_ite_eq',hi,↓reduceIte]

theorem expand (hn : n < N) (a : ℂ) :
    (∑ j : ZMod N, ‖a+root j‖^(2*n)) =
      N * ∑ k ∈ range (n+1), (bin n k)^2*‖a‖^(2*k) := by
  let f := fun k => (n.choose k:ℂ)*a^k
  have h (j : ZMod N) : (a+root j)^n = ∑ i ∈ range (n+1), f i*root j ^ (n-i) := by
    rw [add_pow]
    exact sum_congr rfl fun i _ => by unfold f; ring
  have hc (b : ℂ) (i : ℕ) : (↑(‖b‖^(2*i)):ℂ) = b^i * conj (b^i) := by
    rw [mul_comm 2 i,pow_mul,← norm_pow,← Complex.normSq_eq_norm_sq,Complex.mul_conj]
  apply Complex.ofReal_injective
  simp only [Complex.ofReal_sum,Complex.ofReal_mul,Complex.ofReal_natCast,hc,h]
  rw [diagonal_sum hn f]
  congr 1
  refine sum_congr rfl fun k _ => ?_
  simp only [f,bin,Complex.ofReal_pow,Complex.ofReal_natCast,map_mul,map_natCast]
  ring

end Trinomial

end Kondo
