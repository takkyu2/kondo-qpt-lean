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
theorem check300 : CheckO (diff c1100 c1200) 96 265123 := by
  decide +kernel

theorem site300 : Local (E 0) (v3 1 0 0) 265123 :=
  from_odd r1100 r1200 (by decide) (by decide)
    (by intro a; fin_cases a <;> decide) check300

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
theorem check320 : CheckO (diff c1110 c1210) 96 38467 := by
  decide +kernel

theorem site320 : Local (E 0) (v3 1 1 0) 38467 :=
  from_odd r1110 r1210 (by decide) (by decide)
    (by intro a; fin_cases a <;> decide) check320

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
theorem check322 : CheckO (diff c1111 c1211) 96 11495 := by
  decide +kernel

theorem site322 : Local (E 0) (v3 1 1 1) 11495 :=
  from_odd r1111 r1211 (by decide) (by decide)
    (by intro a; fin_cases a <;> decide) check322

end Routes

end Kondo
