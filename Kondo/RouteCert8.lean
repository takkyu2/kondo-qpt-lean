module

public import Kondo.RouteRep0
public import Kondo.RouteLocal

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Routes

open DOS Real
open scoped ComplexConjugate

variable {m n l i j r : ℕ} {s d g q : ℝ}

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
theorem check800 : CheckE c0400 96 219 := by
  decide +kernel

theorem site800 : Local 0 (v3 4 0 0) 219 :=
  from_even r0400 (by decide)
    (by intro a; fin_cases a <;> decide) check800

end Routes

end Kondo
