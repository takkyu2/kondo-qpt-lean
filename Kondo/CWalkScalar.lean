module

public import Kondo.CWalkRotate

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

theorem scalar_even (z : ℂ) (hn : 2*(2*n) < N) :
    (∑ j : ZMod N, (2*(root j^2*z).re)^(2*n)) =
      (N:ℝ) * ‖z‖^(2*n) * cb n := by
  apply Complex.ofReal_injective
  have he (x : ℂ) : (↑(2*x.re:ℝ):ℂ) = x+conj x := by
    rw [Complex.add_conj]
  simp only [Complex.ofReal_sum,Complex.ofReal_pow,he]
  rw [rotate z hn,sum_eq_single n]
  · rw [show 2*n-n = n by omega,ite_eq_left rfl,Complex.mul_conj,
      Complex.normSq_eq_norm_sq,norm_pow,central,Nat.centralBinom]
    push_cast
    rw [← pow_mul,mul_comm n 2]
  · intro i hi hin
    rw [ite_eq_right (by omega : i ≠ 2*n-i),zero_mul]
  intro hn'
  rw [mem_range] at hn'
  omega

theorem scalar_odd (z : ℂ) (hn : 2*(2*n+1) < N) :
    (∑ j : ZMod N, (2*(root j^2*z).re)^(2*n+1)) = 0 := by
  apply Complex.ofReal_injective
  have he (x : ℂ) : (↑(2*x.re:ℝ):ℂ) = x+conj x := by
    rw [Complex.add_conj]
  simp only [Complex.ofReal_sum,Complex.ofReal_pow,he,Complex.ofReal_zero]
  rw [rotate z hn]
  exact sum_eq_zero fun i _ => by rw [ite_eq_right (by omega : i ≠ 2*n+1-i),zero_mul]

end CWalk

end Kondo
