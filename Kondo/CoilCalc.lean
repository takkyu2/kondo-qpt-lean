module

public import Kondo.CoilDigits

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


def evenCode (a : ℕ → ℕ) (n : ℕ) := pairSum a n * (cb n/(n+1))
def oddCode (a : ℕ → ℕ) (n : ℕ) := pairSum a n * cb (n+1)

def cover (a : ℕ → ℕ) (x y u v : ℕ) : Prop :=
  x*36^160*432 ≤ Reverse.weighted (oddCode a) 36 160*1000000 ∧
  Reverse.weighted (oddCode a) 36 160*1000000 ≤ y*36^160*432 ∧
  Reverse.weighted a 9 160*1000 ≤ u*9^160 ∧
  v*9^160 ≤ Reverse.weighted (pairSum a) 9 160*1000

instance (a : ℕ → ℕ) (x y u v : ℕ) : Decidable (cover a x y u v) := by
  unfold cover; infer_instance

def square (a : ℕ → ℕ) (x y : ℕ) : Prop :=
  x*36^160*24 ≤ Reverse.weighted (evenCode a) 36 160*1000000 ∧
  Reverse.weighted (evenCode a) 36 160*1000000 ≤ y*36^160*24

instance (a : ℕ → ℕ) (x y : ℕ) : Decidable (square a x y) := by unfold square; infer_instance

set_option maxRecDepth 5000 in
set_option maxHeartbeats 5000000 in
theorem cert_axis : cover axisB 7112 7113 2419 5814 := by decide +kernel

end Coil

end Kondo
