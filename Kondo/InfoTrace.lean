module

public import Kondo.InfoGram
public import Kondo.ThermoTrial

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Info

open Thermo

variable {V : Type} [Fintype V] {I : Type} [Fintype I] [DecidableEq I]
  {A B X Y : Op V} {U R C D : Matrix I I ℝ} {p q d α β m : I → ℝ} {w : I → I → ℝ}
  {a b u v t T : ℝ}

theorem diagonalize (L : Levels A) : gram L.U L.e = A := by
  rw [gram,← L.rep_self,L.rep_eq,← Matrix.mul_assoc,← Matrix.mul_assoc,
    L.right,one_mul,Matrix.mul_assoc,L.right,mul_one]

theorem eval (L : Levels A) (p : Config V → ℝ) (B : Op V) :
    trace (gram L.U p * B) = ∑ i, p i * L.rep B i i := by
  rw [gram,Matrix.mul_assoc,Matrix.mul_assoc,trace_mul_comm L.U,Matrix.mul_assoc,L.rep_eq]
  simp [Matrix.trace]

theorem cost_eq (L : Levels A) (U : Matrix (Config V) (Config V) ℝ)
    {q d : Config V → ℝ} (he : gram L.U L.e = diagonal d*gram U q*diagonal d)
    (B : Op V) : (∑ i, L.e i * L.rep B i i) = trace (gram U q * (diagonal d * B * diagonal d)) := by
  rw [← eval,he,Matrix.mul_assoc,Matrix.mul_assoc,trace_mul_comm (diagonal d)]
  simp only [Matrix.mul_assoc]

theorem total (L : Levels A) (U : Matrix (Config V) (Config V) ℝ)
    {q d : Config V → ℝ} (he : gram L.U L.e = diagonal d*gram U q*diagonal d) :
    (∑ i, L.e i) = ∑ x, gram U q x x * d x^2 := by
  have hh := cost_eq L U he 1
  simp only [L.rep_one,Matrix.one_apply_eq,mul_one,diagonal_mul_diagonal,
    Matrix.trace,diag_apply,mul_diagonal] at hh
  simpa only [sq] using hh

end Info

end Kondo
