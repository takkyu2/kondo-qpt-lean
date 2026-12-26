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
theorem check500 : CheckO (diff c1200 c1300) 96 20396 := by
  decide +kernel

theorem site500 : Local (E 0) (v3 2 0 0) 20396 :=
  from_odd r1200 r1300 (by decide) (by decide)
    (by intro a; fin_cases a <;> decide) check500

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
theorem check520 : CheckO (diff c1210 c1310) 96 7775 := by
  decide +kernel

theorem site520 : Local (E 0) (v3 2 1 0) 7775 :=
  from_odd r1210 r1310 (by decide) (by decide)
    (by intro a; fin_cases a <;> decide) check520

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
theorem check522 : CheckO (diff c1211 c1311) 96 3975 := by
  decide +kernel

theorem site522 : Local (E 0) (v3 2 1 1) 3975 :=
  from_odd r1211 r1311 (by decide) (by decide)
    (by intro a; fin_cases a <;> decide) check522

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
theorem check540 : CheckO (diff c1220 c1320) 96 2037 := by
  decide +kernel

theorem site540 : Local (E 0) (v3 2 2 0) 2037 :=
  from_odd r1220 r1320 (by decide) (by decide)
    (by intro a; fin_cases a <;> decide) check540

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
theorem check542 : CheckO (diff c1221 c1321) 96 1299 := by
  decide +kernel

theorem site542 : Local (E 0) (v3 2 2 1) 1299 :=
  from_odd r1221 r1321 (by decide) (by decide)
    (by intro a; fin_cases a <;> decide) check542

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
theorem check544 : CheckO (diff c1222 c1322) 96 536 := by
  decide +kernel

theorem site544 : Local (E 0) (v3 2 2 2) 536 :=
  from_odd r1222 r1322 (by decide) (by decide)
    (by intro a; fin_cases a <;> decide) check544

end Routes

end Kondo
