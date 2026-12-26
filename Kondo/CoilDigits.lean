module

public import Kondo.CoilChar
public import Kondo.RevSquare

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


def adj (n : ℕ) := (9*digit n-digit (n+1))/3
def innerA (n : ℕ) := (digit n-adj n)/2
def skewB (n : ℕ) := innerA (n+1)/(n+1)-adj n
def axisB (n : ℕ) := 9*innerA n+adj n-innerA (n+1)-skewB n
def farA (n : ℕ) := 2*innerA n-axisB n
def farB (n : ℕ) := 2*(farA (n+1)/(n+1))-axisB n
def lastB (n : ℕ) := farA (n+1)/(n+1)-skewB n

def exactAt (n : ℕ) : Prop :=
  3*adj n+digit (n+1)=9*digit n ∧
  2*innerA n+adj n=digit n ∧
  (n+1)*(skewB n+adj n)=innerA (n+1) ∧
  axisB n+innerA (n+1)+skewB n=9*innerA n+adj n ∧
  farA n+axisB n=2*innerA n ∧
  (n+1)*(farB n+axisB n)=2*farA (n+1) ∧
  (n+1)*(lastB n+skewB n)=farA (n+1)

instance (n : ℕ) : Decidable (exactAt n) := by unfold exactAt; infer_instance

def verified : ℕ → Bool :=
  Nat.rec (motive := fun _ => Bool) true (fun n a => a && decide (exactAt n))

theorem verified_succ (n : ℕ) : verified (n+1) = (verified n && decide (exactAt n)) := rfl

theorem verified_at (h : verified m) (hn : n < m) : exactAt n := by
  induction m with
  | zero => omega
  | succ m ih =>
    simp only [verified_succ,Bool.and_eq_true,decide_eq_true_eq] at h
    by_cases ht : n=m
    · exact ht ▸ h.2
    exact ih h.1 (by omega)

set_option maxRecDepth 4500 in
set_option maxHeartbeats 3500000 in
theorem signs : verified 164 := by decide +kernel

set_option maxRecDepth 4500 in
theorem moment_check : checked 164 := by decide +kernel

end Coil

end Kondo
