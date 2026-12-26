module

public import Kondo.ShearBand

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology Set NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Pulse

open Choi

variable {I A T : Type} [Fintype I] [DecidableEq I] [Fintype A] [Fintype T]

theorem linear_exp {E : Type} [NormedRing E] [NormedAlgebra ℝ E] [CompleteSpace E]
    {D : E} (h : D*D = 0) (t : ℝ) : exp (t • D) = 1 + t • D := by
  let f : ℝ → E := fun s => exp (s • D) - s • D
  have hd (x : ℝ) : HasDerivAt f 0 x := by
    simpa only [fixed h,one_smul,sub_self,f] using!
      (hasDerivAt_exp_smul_const D x).sub ((hasDerivAt_id' x).smul_const D)
  have he := is_const_of_deriv_eq_zero (fun x => (hd x).differentiableAt)
    (fun x => (hd x).deriv) t 0
  simpa only [f,zero_smul,exp_zero,sub_zero,sub_eq_iff_eq_add] using he

def tag (U : Matrix I I ℝ) (r : ℝ) : Matrix I I ℝ :=
  (1 - Uᵀ*U) + r • (Uᵀ*U)

omit [Fintype I] [DecidableEq I] in
theorem dagger (U V : Matrix I I ℝ) : (U ⊗ₖ V)ᵀ = Uᵀ ⊗ₖ Vᵀ := rfl

theorem attach {U : Matrix I I ℝ} (h : U*U=0) (r : ℝ) : tag U r * U = U := by
  simp only [tag,add_mul,sub_mul,one_mul,smul_mul_assoc,mul_assoc,h,mul_zero,smul_zero,
    sub_zero,add_zero]

theorem detach {U : Matrix I I ℝ} (h : U*U=0) (r : ℝ) : Uᵀ * tag U r = Uᵀ := by
  have he := congrArg Matrix.transpose (attach h r)
  simpa only [transpose_mul,tag,transpose_add,transpose_sub,transpose_smul,transpose_one,
    transpose_transpose] using he

theorem single_pair {U : Matrix I I ℝ} (h : U*U=0) (r s t : ℝ) :
    (exp (t • (U ⊗ₖ U)))ᵀ * (tag U r ⊗ₖ tag U s) * exp (t • (U ⊗ₖ U)) =
    (tag U r ⊗ₖ tag U s + (t • (Uᵀ*U)) ⊗ₖ (t • (Uᵀ*U))) +
      (t • (U ⊗ₖ U) + t • (Uᵀ ⊗ₖ Uᵀ)) := by
  have hd : (U ⊗ₖ U) * (U ⊗ₖ U) = 0 := by rw [← mul_kronecker_mul,h]; simp
  have he : exp (t • (U ⊗ₖ U)) = 1 + t • (U ⊗ₖ U) := linear_exp hd t
  rw [he]
  simp only [transpose_add,transpose_one,transpose_smul,dagger,
    add_mul,mul_add,one_mul,mul_one,smul_mul_assoc,mul_smul_comm,← mul_kronecker_mul,
    detach h,attach h,smul_kronecker,kronecker_smul,smul_add]
  abel

end Pulse

end Kondo
