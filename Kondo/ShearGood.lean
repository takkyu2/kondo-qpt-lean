module

public import Kondo.ShearExp

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology Set NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Pulse

open Choi

variable {I A T : Type} [Fintype I] [DecidableEq I] [Fintype A] [Fintype T]

theorem one_channel {U : Matrix I I ℝ} (h : U*U=0) (v : Bool → ℝ) (x : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    Choi.Good (fun a b => amp x a b •
      ((exp (t • (U ⊗ₖ U)))ᵀ *
        (tag U (v a + orient x a b * t) ⊗ₖ tag U (v b + orient x b a * t)) *
        exp (t • (U ⊗ₖ U)))) := by
  have h1 := band (fun a => tag U (v a)) (t • (Uᵀ*U)) x
  have h2 := ((coeff U x).add (coeff Uᵀ x)).scale ht
  convert h1.add h2 using 1
  funext a b
  have he : orient x b a = -orient x a b := by cases a <;> cases b <;> simp [orient]
  rw [single_pair h, he]
  simp only [tag,neg_mul,neg_smul,smul_add,add_smul,add_assoc,smul_smul,sub_eq_add_neg]
  rw [mul_comm t]

end Pulse

end Kondo
