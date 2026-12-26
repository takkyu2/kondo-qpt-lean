module

public import Kondo.GasRatio
public import Kondo.GasEigen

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

theorem pack_regular (p : Pieces N w X) (d : Dilute N w q) (U : Finset T) :
    Regular (pack X U) := by
  intro v hv
  induction U using Finset.strongInductionOn with
  | _ U ih =>
    rcases U.eq_empty_or_nonempty with rfl|⟨i,hi⟩
    · simpa [pack,p.nil] using size_strict hv
    · exact lt_of_lt_of_le (mul_pos (show 0 < 1 - q i by linarith [d.small i])
        (ih _ (erase_ssubset hi))) (backstep X hi v (step_bound p d _ v i))

end Polymer

end Kondo
