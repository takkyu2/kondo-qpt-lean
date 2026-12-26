module

public import Kondo.RouteRep0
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
theorem check200 : CheckE c0100 96 322786 := by
  decide +kernel

theorem site200 : Local 0 (v3 1 0 0) 322786 :=
  from_even r0100 (by decide)
    (by intro a; fin_cases a <;> decide) check200

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
theorem check220 : CheckE c0110 96 34798 := by
  decide +kernel

theorem site220 : Local 0 (v3 1 1 0) 34798 :=
  from_even r0110 (by decide)
    (by intro a; fin_cases a <;> decide) check220

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
theorem check222 : CheckE c0111 96 10197 := by
  decide +kernel

theorem site222 : Local 0 (v3 1 1 1) 10197 :=
  from_even r0111 (by decide)
    (by intro a; fin_cases a <;> decide) check222

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
theorem check210 : CheckO (diff c1100 c1110) 96 156325 := by
  decide +kernel

theorem site210 : Local (E 0) (v3 0 1 0) 156325 :=
  from_odd r1100.first r1110 (by decide) (by decide)
    (by intro a; fin_cases a <;> decide) check210

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
theorem check221 : CheckO (diff c1110 c1111) 96 16187 := by
  decide +kernel

theorem site221 : Local (E 0) (v3 0 1 1) 16187 :=
  from_odd r1110.last.first r1111 (by decide) (by decide)
    (by intro a; fin_cases a <;> decide) check221

end Routes

end Kondo
