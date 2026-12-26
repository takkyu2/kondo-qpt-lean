module

public import Kondo.BitExp

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Pulse

open Choi Fold

variable {I D : Type} [Fintype I] [DecidableEq I] [Fintype D] [DecidableEq D]
  {A C : Matrix I I ℝ} {G : Matrix D D ℝ}
  {U S : Matrix I D ℝ} {V : Matrix D I ℝ}

def window (U : Matrix I D ℝ) (V : Matrix D I ℝ) : Matrix D D ℝ →L[ℝ] Matrix I I ℝ :=
  let f : Matrix D D ℝ →ₗ[ℝ] Matrix I I ℝ := {
    toFun := fun X => U * X * V
    map_add' := by intro X Y; rw [Matrix.mul_add,Matrix.add_mul]
    map_smul' := by intro x X; rw [Matrix.mul_smul,Matrix.smul_mul]; rfl }
  ⟨f,f.continuous_of_finiteDimensional⟩

theorem divided_deriv (hu : U * G = A * U + C * S)
    (hs : S * G = A * S) (hv : S * V = 1) (t s : ℝ) :
    HasDerivAt (fun x : ℝ => exp ((x*t) • A) * (U * exp (((1-x)*t) • G) * V))
      ((-t) • (exp ((s*t) • A) * C * exp (((1-s)*t) • A))) s := by
  have hl := (hasDerivAt_exp_smul_const A (s*t)).scomp s ((hasDerivAt_id' s).mul_const t)
  have hr := (hasDerivAt_exp_smul_const' G ((1-s)*t)).scomp s
    (((hasDerivAt_id' s).const_sub 1).mul_const t)
  have hh := hl.mul ((window U V).hasFDerivAt.comp_hasDerivAt s hr)
  simp only [Function.comp_def,one_mul,neg_mul] at hh
  convert! hh using 1
  change _ = _ * (U * exp (((1-s)*t) • G) * V) + _ * (U * ((-t) • (G * exp (((1-s)*t) • G))) * V)
  rw [Matrix.mul_smul U,Matrix.smul_mul (-t) _ V,← Matrix.mul_assoc U G,hu,Matrix.add_mul,Matrix.add_mul,
    Matrix.mul_assoc C S,← inter_exp hs.symm,Matrix.mul_assoc C (exp _ * S),Matrix.mul_assoc _ S,hv,Matrix.mul_one]
  simp only [Matrix.mul_assoc,Matrix.smul_mul,Matrix.mul_smul,smul_add,Matrix.mul_add,neg_smul,Matrix.mul_neg]
  abel

end Pulse

end Kondo
