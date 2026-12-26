module

public import Kondo.CoilCalc

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Coil

open Real DOS Reverse Bloch Radial
open scoped ComplexConjugate

variable {N n m p q L : ℕ} [NeZero N] {h s d : ℝ} {u a : ℂ}


set_option maxRecDepth 5000 in
set_option maxHeartbeats 5000000 in
theorem cert_inner : square innerA 1544 1545 := by decide +kernel

set_option maxRecDepth 5000 in
set_option maxHeartbeats 5000000 in
theorem cert_outer : square farA 718 719 := by decide +kernel

set_option maxRecDepth 5000 in
set_option maxHeartbeats 5000000 in
theorem cert_skew : cover skewB 411 412 505 253 := by decide +kernel

set_option maxRecDepth 5000 in
set_option maxHeartbeats 5000000 in
theorem cert_far : cover farB 627 628 920 796 := by decide +kernel

set_option maxRecDepth 5000 in
set_option maxHeartbeats 5000000 in
theorem cert_last : cover lastB 1216 1217 1165 1326 := by decide +kernel

end Coil

end Kondo
