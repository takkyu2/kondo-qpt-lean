module

public import Kondo.InfoTrace
public import Kondo.ThermoTangent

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

variable {d : Config V → ℝ}

theorem diag_expect (L : Levels A) (q d : Config V → ℝ) :
    (∑ x, gram L.U q x x * d x) = ∑ i, q i * L.rep (diagonal d) i i := by
  rw [← eval]
  simp only [Matrix.trace,diag_apply,mul_diagonal]

theorem weight (L : Levels A) (ha : Aᵀ = A) (T : ℝ) (d : Config V → ℝ) :
    (∑ x, gram L.U (Thermo.mass L T) x x * d x) = gibbs A T false (diagonal d) := by
  rw [diag_expect,avg L ha]

theorem prior (L : Levels A) (ha : Aᵀ = A) (ht : 0 < T) (d : Config V → ℝ) :
    T*(∑ x, gram L.U (fun j => Thermo.mass L T j * Real.log (Thermo.mass L T j)) x x * d x) =
      gibbs A T false (diagonal d) * free A T - gibbs A T false (diagonal d * A) := by
  rw [diag_expect,avg L ha,avg L ha,L.rep_mul,L.rep_self]
  simp only [Finset.mul_sum,Finset.sum_mul,← sum_sub_distrib,mul_diagonal]
  refine sum_congr rfl fun i _ => ?_
  linarith only [congrArg (fun x => Thermo.mass L T i * L.rep (diagonal d) i i * x)
    (mass_free L ha ht i)]

theorem posterior (L : Levels A) (M : Levels B) (ha : Aᵀ = A)
    (he : gram M.U M.e = diagonal d * gram L.U (Thermo.mass L T) * diagonal d) (X : Op V) :
    (∑ i, M.e i * M.rep X i i) = gibbs A T false (diagonal d * X * diagonal d) := by
  rw [cost_eq M L.U he,eval,avg L ha]

end Info

end Kondo
