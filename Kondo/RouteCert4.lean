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
theorem check400 : CheckE c0200 96 12609 := by
  decide +kernel

theorem site400 : Local 0 (v3 2 0 0) 12609 :=
  from_even r0200 (by decide)
    (by intro a; fin_cases a <;> decide) check400

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
theorem check420 : CheckE c0210 96 4431 := by
  decide +kernel

theorem site420 : Local 0 (v3 2 1 0) 4431 :=
  from_even r0210 (by decide)
    (by intro a; fin_cases a <;> decide) check420

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
theorem check422 : CheckE c0211 96 2273 := by
  decide +kernel

theorem site422 : Local 0 (v3 2 1 1) 2273 :=
  from_even r0211 (by decide)
    (by intro a; fin_cases a <;> decide) check422

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
theorem check440 : CheckE c0220 96 1203 := by
  decide +kernel

theorem site440 : Local 0 (v3 2 2 0) 1203 :=
  from_even r0220 (by decide)
    (by intro a; fin_cases a <;> decide) check440

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
theorem check442 : CheckE c0221 96 795 := by
  decide +kernel

theorem site442 : Local 0 (v3 2 2 1) 795 :=
  from_even r0221 (by decide)
    (by intro a; fin_cases a <;> decide) check442

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
theorem check444 : CheckE c0222 96 357 := by
  decide +kernel

theorem site444 : Local 0 (v3 2 2 2) 357 :=
  from_even r0222 (by decide)
    (by intro a; fin_cases a <;> decide) check444

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
theorem check410 : CheckO (diff c1200 c1210) 96 5342 := by
  decide +kernel

theorem site410 : Local (E 0) (v3 0 2 0) 5342 :=
  from_odd r1200.first r1210.first (by decide) (by decide)
    (by intro a; fin_cases a <;> decide) check410

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
theorem check421 : CheckO (diff c1210 c1211) 96 1399 := by
  decide +kernel

theorem site421 : Local (E 0) (v3 0 2 1) 1399 :=
  from_odd r1210.last.first r1211.first (by decide) (by decide)
    (by intro a; fin_cases a <;> decide) check421

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
theorem check430 : CheckO (diff c1210 c1220) 96 4789 := by
  decide +kernel

theorem site430 : Local (E 0) (v3 1 2 0) 4789 :=
  from_odd r1210.first r1220 (by decide) (by decide)
    (by intro a; fin_cases a <;> decide) check430

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
theorem check432 : CheckO (diff c1211 c1221) 96 2278 := by
  decide +kernel

theorem site432 : Local (E 0) (v3 1 2 1) 2278 :=
  from_odd r1211.first r1221 (by decide) (by decide)
    (by intro a; fin_cases a <;> decide) check432

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
theorem check441 : CheckO (diff c1220 c1221) 96 248 := by
  decide +kernel

theorem site441 : Local (E 0) (v3 0 2 2) 248 :=
  from_odd r1220.last.first r1221.last.first (by decide) (by decide)
    (by intro a; fin_cases a <;> decide) check441

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
theorem check443 : CheckO (diff c1221 c1222) 96 682 := by
  decide +kernel

theorem site443 : Local (E 0) (v3 1 2 2) 682 :=
  from_odd r1221.last.first r1222 (by decide) (by decide)
    (by intro a; fin_cases a <;> decide) check443

end Routes

end Kondo
