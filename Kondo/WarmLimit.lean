module

public import Kondo.WarmPair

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

theorem comparison (h : Quad P A B C) (ht : 0 ≤ trace (A^(n+1)))
    (he : ∀ s : ℝ, trace (P s ^ (n+1)) ^ 2 ≤
      Real.exp (2*(n+1:ℝ)*c*s^2) * trace (P 0 ^ (n+1)) ^ 2) :
    trace (C*A^n) + paths A B n/2 ≤ c*trace (A^(n+1)) := by
  have hh := trace_power h n
  have hs (s : ℝ) : trace (P s ^ (n+1)) ≤
      Real.exp ((n+1:ℝ)*c*s^2)*trace (A^(n+1)) := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow,← Real.exp_nat_mul]
    have ht' := he s
    rw [h.at_zero] at ht'
    push_cast
    convert ht' using 3
    ring
  have hv := hh.gaussian ht hs
  rw [mul_assoc (n+1:ℝ)] at hv
  exact (mul_le_mul_iff_right₀ (by positivity : (0:ℝ) < n+1)).mp hv

end Warm

end Kondo
