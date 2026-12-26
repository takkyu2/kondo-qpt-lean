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
theorem check700 : CheckO (diff c1300 c1400) 96 2963 := by
  decide +kernel

theorem site700 : Local (E 0) (v3 3 0 0) 2963 :=
  from_odd r1300 r1400 (by decide) (by decide)
    (by intro a; fin_cases a <;> decide) check700

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
theorem check720 : CheckO (diff c1310 c1410) 96 1805 := by
  decide +kernel

theorem site720 : Local (E 0) (v3 3 1 0) 1805 :=
  from_odd r1310 r1410 (by decide) (by decide)
    (by intro a; fin_cases a <;> decide) check720

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
theorem check722 : CheckO (diff c1311 c1411) 96 1220 := by
  decide +kernel

theorem site722 : Local (E 0) (v3 3 1 1) 1220 :=
  from_odd r1311 r1411 (by decide) (by decide)
    (by intro a; fin_cases a <;> decide) check722

end Routes

end Kondo
