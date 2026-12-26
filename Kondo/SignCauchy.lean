module

public import Kondo.SignMask

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace SpinSign

open Choi Fold Sectors

variable {V S I : Type} [Fintype V] [Fintype S] [Fintype I] [DecidableEq S] [DecidableEq I]
  {o : V → ℕ} {J : V → V → ℝ} {η : V → ℝ}
  {A B : Op V} {g u T x : ℝ}

theorem one_ratio (A : Mat V) :
    trace (A ⊗ₖ A) ≤ (Fintype.card V + 1 : ℝ) * trace ((A ⊗ₖ A) * mask V) := by
  have hi : (∑ p : Count V, trace (A * sector p)) = trace A := by
    rw [← trace_sum,← Finset.mul_sum,sectors,mul_one]
  have h := sum_mul_sq_le_sq_mul_sq univ (fun _ : Count V => (1:ℝ))
    (fun p => trace (A * sector p))
  simp only [one_mul,hi,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,
    Nat.cast_add,Nat.cast_one,mul_one,sq] at h
  simp only [mask,Finset.mul_sum,← mul_kronecker_mul,trace_sum,trace_kronecker]
  simpa only [Finset.mul_sum] using h

theorem block_ratio {B : Duo (Bits V)} (h : Choi.Good (fun _ _ : Unit => B)) :
    trace B ≤ (Fintype.card V + 1 : ℝ) * trace (B * mask V) := by
  obtain ⟨D,_,A,ha⟩ := h
  dsimp only at ha
  rw [ha () (),Finset.sum_mul,trace_sum,trace_sum,Finset.mul_sum]
  exact sum_le_sum fun i _ => one_ratio _


end SpinSign

end Kondo
