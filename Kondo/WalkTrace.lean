module

public import Kondo.WalkDot
public import Kondo.WalkPerm

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Diffusion

open Real Trinomial

variable {V : Type} [Fintype V] [DecidableEq V] {J K : V → V → ℝ} {η f v w : V → ℝ}
  {T B P X Y : Matrix V V ℝ} {o : V → ℕ} {ω : Op V →ₗ[ℝ] ℝ}
  {a g C D ε k e r s t c : ℝ} {n m L : ℕ} {i j : V}

def monitor (T X : Matrix V V ℝ) (n : ℕ) := trace (T^n*X) / (Fintype.card V : ℝ)

def smooth (T X : Matrix V V ℝ) (n : ℕ) :=
  (monitor T X (2*n)+monitor T X (2*n+1))/2

omit [DecidableEq V] in
theorem sum_mixed (X P A B : Matrix V V ℝ) :
    (∑ i, mixed X (A.col i) (P *ᵥ B.col i)) = trace (B*Aᵀ*(X*P)) := by
  rw [Matrix.mul_assoc,trace_mul_comm,Matrix.mul_assoc]
  simp only [trace,diag_apply,Matrix.mul_apply,Matrix.transpose_apply,mixed,Matrix.mulVec,
    dotProduct,Matrix.col,Finset.mul_sum,mul_assoc]

theorem contract (h : Graph J η T) (X P A : Matrix V V ℝ) :
    (∑ i, mixed X ((1-T) *ᵥ A.col i) (P *ᵥ A.col i)) =
      trace (A*Aᵀ*(1-T)*(X*P)) := by
  have hv (i : V) : (1-T) *ᵥ A.col i = ((1-T)*A).col i := rfl
  simp only [hv,sum_mixed,transpose_mul,transpose_sub,transpose_one,h.sym,
    Matrix.mul_assoc]

theorem pure (h : Graph J η T) (X P : Matrix V V ℝ) (n : ℕ) :
    (∑ i, mixed X ((1-T) *ᵥ packet T n i) (P *ᵥ packet T n i))/Fintype.card V =
      monitor T (X*P) (2*n) - monitor T (X*P) (2*n+1) := by
  unfold packet
  rw [contract h,transpose_pow,h.sym,← pow_add,← two_mul,mul_sub,mul_one,
    ← pow_succ,sub_mul,trace_sub,sub_div]
  rfl

end Diffusion

end Kondo
