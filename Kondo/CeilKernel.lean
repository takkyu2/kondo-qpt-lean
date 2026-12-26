module

public import Kondo.CeilInverse
public import Kondo.CeilJensen

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Gas

open Kondo.Flow

variable {I : Type} [Fintype I] [DecidableEq I] {P Q : Matrix I I ℝ}
  {α β : ℝ} {f : I → ℝ}

theorem chain_kernel (hn : ∀ i j, 0 ≤ P i j) (ha : 0 ≤ α)
    (hr : ∀ i, 24*α*(∑ j, P i j) ≤ 1/2) (hs : Pᵀ = P)
    (hb : 0 ≤ β) (hq : ∀ i, ∑ j, P i j ^ 2 ≤ β) :
    ∃ K : Matrix I I ℝ, Kᵀ = K ∧ (∀ i j, 0 ≤ K i j) ∧
      (∀ i j, P i j + 12*α*(∑ z, P i z * K z j) ≤ K i j) ∧
      ∀ i, ∑ j, K i j^2 ≤ 4*β := by
  let A := (12*α) • P
  have hA : ∀ i j, 0 ≤ A i j := fun i j => mul_nonneg (by positivity) (hn i j)
  have hR (i : I) : ∑ j, A i j ≤ 1/2 := by
    simp only [A,Matrix.smul_apply,smul_eq_mul,← Finset.mul_sum]
    linarith only [hr i]
  let U := (1-A)⁻¹
  have hu := min_pos hA hR
  have he : (1-A)*U = 1 := Matrix.mul_nonsing_inv _ (min_unit hA hR)
  have hf : U*(1-A) = 1 := Matrix.nonsing_inv_mul _ (min_unit hA hR)
  have ha' : P*(1-A) = (1-A)*P := by
    simp [A,mul_sub,sub_mul]
  have hpu : P*U = U*P := by
    calc
      _ = (U*(1-A))*(P*U) := by rw [hf,one_mul]
      _ = U*P := by
        rw [mul_assoc,← mul_assoc (1-A),← ha',mul_assoc P,he,mul_one]
  have hs' : Uᵀ = U := by
    unfold U A
    rw [Matrix.transpose_nonsing_inv,transpose_sub,transpose_one,transpose_smul,hs]
  refine ⟨U*P,by rw [transpose_mul,hs,hs',hpu],fun i j => ?_,fun i j => ?_,
    mix_rows hu (min_row hA hR) hb hq⟩
  · exact sum_nonneg fun z _ => mul_nonneg (hu i z) (hn z j)
  have hk : U*P = P+A*(U*P) := by
    calc
      _ = (1+A*U)*P := by exact congrArg (· * P) (min_law hA hR)
      _ = _ := by rw [add_mul,one_mul,mul_assoc]
  apply le_of_eq
  have h := congrArg (fun M : Matrix I I ℝ => M i j) hk.symm
  simpa only [A,smul_mul_assoc,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul,
    Matrix.mul_apply] using h

end Gas

end Kondo
