module

public import Kondo.ThermoFree

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Thermo

open Choi Mirror

variable {V W D I : Type} [Fintype V] [Fintype W] [Fintype D] [Fintype I] [DecidableEq I]
  {l r : W → V} (h : Function.Bijective (Sum.elim l r))
  {J K : V → V → ℝ} {η f a b : V → ℝ} {σ : W → ℝ} {Z : Atom}
  {A B X Y : Op V} {c d t T : ℝ}

theorem normal (ha : Aᵀ = A) (T : ℝ) :
    0 < partitionQ A T false := by rw [← Warm.partition]; exact positive ha T

theorem weights (L : Levels A) (T : ℝ) :
    trace (heat A T) = ∑ i, Real.exp (-L.e i/T) := by
  rw [← L.trace_rep,L.heat_rep,trace_diagonal]

theorem sum_mass (L : Levels A) (ha : Aᵀ = A) (T : ℝ) (X : Op V) :
    trace (heat A T)*gibbs A T false X =
      ∑ i, Real.exp (-L.e i/T)*L.rep X i i := by
  rw [Warm.partition,← Warm.mean (normal ha T),L.heat_trace]

theorem rep_transition (L : Levels A) (M : Levels B) :
    L.rep B = (M.Uᵀ*L.U)ᵀ * diagonal M.e * (M.Uᵀ*L.U) := by
  rw [L.rep_eq,transpose_mul,transpose_transpose,← M.rep_self,M.rep_eq]
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc M.U M.Uᵀ,M.right,one_mul,
    ← Matrix.mul_assoc M.U M.Uᵀ,M.right,one_mul]

end Thermo

end Kondo
