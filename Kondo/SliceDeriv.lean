module

public import Kondo.BitNorm

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Pulse

open Choi Fold

variable {V : Type} [Fintype V] {o : V → ℕ} {J : V → V → ℝ}
  {A X Y : Op V} {g u a t r : ℝ}

variable {I D : Type} [Fintype I] [DecidableEq I] [Fintype D] [DecidableEq D]
  {M : Matrix I I ℝ} {G : Matrix D D ℝ} {U R : Matrix I D ℝ} {B : Matrix D I ℝ}

theorem moving_deriv (hu : U * G = M * U + R) (t s : ℝ) :
    HasDerivAt (fun x : ℝ => exp ((x*t) • M) * (U * exp (((1-x)*t) • G) * B))
      ((-t) • (exp ((s*t) • M) * (R * exp (((1-s)*t) • G) * B))) s := by
  have hl := (hasDerivAt_exp_smul_const M (s*t)).scomp s ((hasDerivAt_id' s).mul_const t)
  have hr := (hasDerivAt_exp_smul_const' G ((1-s)*t)).scomp s
    (((hasDerivAt_id' s).const_sub 1).mul_const t)
  have hh := hl.mul ((window U B).hasFDerivAt.comp_hasDerivAt s hr)
  simp only [Function.comp_def,one_mul,neg_mul] at hh
  convert! hh using 1
  change _ = _ * (U * exp (((1-s)*t) • G) * B) + _ * (U * ((-t) • (G * exp (((1-s)*t) • G))) * B)
  rw [Matrix.mul_smul U,Matrix.smul_mul (-t) _ B,← Matrix.mul_assoc U G,hu]
  simp only [Matrix.mul_assoc,Matrix.smul_mul,Matrix.mul_smul,smul_add,Matrix.add_mul,
    Matrix.mul_add,neg_smul,Matrix.mul_neg]
  abel

theorem turn_slice (M C X : Matrix I I ℝ) (s : ℝ) :
    exp (s • M) * (C * X) =
      exp (s • M) * C * exp ((-s) • M) * (exp (s • M) * X) := by
  rw [← Matrix.mul_assoc _ (exp (s • M)),Matrix.mul_assoc _ (exp ((-s) • M)),
    ← Matrix.exp_add_of_commute _ _ (((Commute.refl M).smul_left _).smul_right _),
    ← add_smul,neg_add_cancel,zero_smul,exp_zero,Matrix.mul_one,Matrix.mul_assoc]

end Pulse

end Kondo
