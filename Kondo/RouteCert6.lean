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
theorem check600 : CheckE c0300 96 1258 := by
  decide +kernel

theorem site600 : Local 0 (v3 3 0 0) 1258 :=
  from_even r0300 (by decide)
    (by intro a; fin_cases a <;> decide) check600

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
theorem check620 : CheckE c0310 96 764 := by
  decide +kernel

theorem site620 : Local 0 (v3 3 1 0) 764 :=
  from_even r0310 (by decide)
    (by intro a; fin_cases a <;> decide) check620

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
theorem check622 : CheckE c0311 96 524 := by
  decide +kernel

theorem site622 : Local 0 (v3 3 1 1) 524 :=
  from_even r0311 (by decide)
    (by intro a; fin_cases a <;> decide) check622

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
theorem check640 : CheckE c0320 96 326 := by
  decide +kernel

theorem site640 : Local 0 (v3 3 2 0) 326 :=
  from_even r0320 (by decide)
    (by intro a; fin_cases a <;> decide) check640

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
theorem check642 : CheckE c0321 96 249 := by
  decide +kernel

theorem site642 : Local 0 (v3 3 2 1) 249 :=
  from_even r0321 (by decide)
    (by intro a; fin_cases a <;> decide) check642

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
theorem check610 : CheckO (diff c1300 c1310) 96 307 := by
  decide +kernel

theorem site610 : Local (E 0) (v3 0 3 0) 307 :=
  from_odd r1300.first r1310.first (by decide) (by decide)
    (by intro a; fin_cases a <;> decide) check610

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
theorem check621 : CheckO (diff c1310 c1311) 96 143 := by
  decide +kernel

theorem site621 : Local (E 0) (v3 0 3 1) 143 :=
  from_odd r1310.last.first r1311.first (by decide) (by decide)
    (by intro a; fin_cases a <;> decide) check621

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
theorem check630 : CheckO (diff c1310 c1320) 96 677 := by
  decide +kernel

theorem site630 : Local (E 0) (v3 1 3 0) 677 :=
  from_odd r1310.first r1320.first (by decide) (by decide)
    (by intro a; fin_cases a <;> decide) check630

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
theorem check632 : CheckO (diff c1311 c1321) 96 427 := by
  decide +kernel

theorem site632 : Local (E 0) (v3 1 3 1) 427 :=
  from_odd r1311.first r1321.first (by decide) (by decide)
    (by intro a; fin_cases a <;> decide) check632

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
theorem check641 : CheckO (diff c1320 c1321) 96 43 := by
  decide +kernel

theorem site641 : Local (E 0) (v3 0 3 2) 43 :=
  from_odd r1320.last.first r1321.last.first (by decide) (by decide)
    (by intro a; fin_cases a <;> decide) check641

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
theorem check643 : CheckO (diff c1321 c1322) 96 175 := by
  decide +kernel

theorem site643 : Local (E 0) (v3 1 3 2) 175 :=
  from_odd r1321.last.first r1322.first (by decide) (by decide)
    (by intro a; fin_cases a <;> decide) check643

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
theorem check650 : CheckO (diff c1320 c1330) 96 491 := by
  decide +kernel

theorem site650 : Local (E 0) (v3 2 3 0) 491 :=
  from_odd r1320.first r1330 (by decide) (by decide)
    (by intro a; fin_cases a <;> decide) check650

end Routes

end Kondo
