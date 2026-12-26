module

public import Kondo.RouteRep1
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
theorem check100 : CheckO (diff c1000 c1100) 96 8045526 := by
  decide +kernel

theorem site100 : Local (E 0) (v3 0 0 0) 8045526 :=
  from_odd r1000 r1100 (by decide) (by decide)
    (by intro a; fin_cases a <;> decide) check100

end Routes

end Kondo
