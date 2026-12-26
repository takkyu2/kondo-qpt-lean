module

public import Kondo.PulseGram

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology Set NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Pulse

open Choi

variable {I A T : Type} [Fintype I] [DecidableEq I] [Fintype A] [Fintype T]

omit [Fintype I] [Fintype A] [DecidableEq I] in
theorem pair (P Q : A → Matrix I I ℝ) {r s t : ℝ}
    (hr : 0 < r) (hs : s^2 ≤ r*t) :
    Choi.Good (fun a b => r • (P a ⊗ₖ P b) + s • (P a ⊗ₖ Q b + Q a ⊗ₖ P b)
      + t • (Q a ⊗ₖ Q b)) := by
  have h1 := (single (fun a => P a + (s/r) • Q a)).scale hr.le
  have ht : 0 ≤ t-s^2/r := sub_nonneg.mpr ((div_le_iff₀ hr).mpr (by rwa [mul_comm t]))
  have h2 := (single Q).scale ht
  have he (a b : A) : r • (P a ⊗ₖ P b) + s • (P a ⊗ₖ Q b + Q a ⊗ₖ P b)
      + t • (Q a ⊗ₖ Q b) =
      r • ((P a + (s/r) • Q a) ⊗ₖ (P b + (s/r) • Q b)) + (t-s^2/r) • (Q a ⊗ₖ Q b) := by
    simp only [add_kronecker,kronecker_add,smul_kronecker,kronecker_smul,smul_add,smul_smul,
      mul_div_cancel₀ s hr.ne',show r*(s/r*(s/r)) = s^2/r by field_simp]
    rw [sub_smul]
    abel
  simp_rw [he]
  exact h1.add h2

theorem cost (x : ℝ) :
    let k := Real.exp (x^2/2)
    0 < k+1 ∧ 0 < k+1-x^2 ∧ x^2 ≤ (k+1)*(k-1+x^2) ∧ (-x)^2 ≤ (k+1-x^2)*(k-1) := by
  let k := Real.exp (x^2/2)
  have hk : 1 ≤ k := Real.one_le_exp (by positivity)
  have hp : 0 < k := Real.exp_pos _
  have hc := Real.self_le_sinh_iff.mpr (show 0 ≤ x^2/2 by positivity)
  rw [Real.sinh_eq, Real.exp_neg] at hc
  have hd : x^2 ≤ k - k⁻¹ := by unfold k; linarith
  have hm := mul_le_mul_of_nonneg_right hd hp.le
  rw [sub_mul,inv_mul_cancel₀ hp.ne'] at hm
  change 0 < k+1 ∧ 0 < k+1-x^2 ∧ x^2 ≤ (k+1)*(k-1+x^2) ∧ (-x)^2 ≤ (k+1-x^2)*(k-1)
  refine ⟨by linarith,by linarith [inv_pos.mpr hp],?_,?_⟩
  · nlinarith [mul_nonneg (sq_nonneg x) hp.le]
  · nlinarith

end Pulse

end Kondo
