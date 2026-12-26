module

public import Kondo.GasShift
public import Kondo.GasNorm
public import Kondo.GasRatio

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Polymer

open Kondo.Flow

variable {T : Type} [DecidableEq T] {N : T → Finset T} {w q : T → ℝ}
  {R S U : Finset T} {i : T} {b : ℝ}
variable {V : Type} [Fintype V] {X G : Finset T → Op V}

def penalty (N : T → Finset T) (q : T → ℝ) (U : Finset T) :=
  ∑ i ∈ U, q i * ∑ j ∈ N i, q j

theorem drift_total (p : Pieces N w X) (d : Dilute N w q)
    (U : Finset T) (r : Bool) :
    Relative (∑ i ∈ U, pack (drift X i r) U) (pack X U) (2 * penalty N q U) := by
  rw [penalty,Finset.mul_sum]
  apply Relative.sum
  intro i _
  rw [← mul_assoc]
  exact fun v => relative p d U v i (p.drifting d.w0 i r) (p.cancel i r)

theorem drift_left (p : Pieces N w X) (d : Dilute N w q) (U : Finset T) :
    Relative ((∑ i ∈ U, pack (pin X i) U) - (∑ i ∈ U, X {i}) * pack X U)
      (pack X U) (2 * penalty N q U) := by
  simpa only [drift_pack,Bool.false_eq_true,↓reduceIte,sum_sub_distrib,Finset.sum_mul]
    using drift_total p d U false

theorem drift_right (p : Pieces N w X) (d : Dilute N w q) (U : Finset T) :
    Relative ((∑ i ∈ U, pack (pin X i) U) - pack X U * (∑ i ∈ U, X {i}))
      (pack X U) (2 * penalty N q U) := by
  simpa only [drift_pack,↓reduceIte,sum_sub_distrib,Finset.mul_sum] using drift_total p d U true

end Polymer

end Kondo
