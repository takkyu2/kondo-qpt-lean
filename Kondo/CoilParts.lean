module

public import Kondo.RadialShift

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


def drift (N n p q : ℕ) [NeZero N] (a : ℂ) :=
  a*tot N n p (q+1) a 1 - conj a*tot N n (p+1) q a 1

def grad (N n p q : ℕ) [NeZero N] (a : ℂ) :=
  9*((q:ℂ)-p)*tot N n p q a 1

theorem grad_zero (a : ℂ) (hp : p < N) (hq : q < N) :
    grad N 0 p q a = 0 := by
  simp only [grad,tot,pow_zero,mul_one,mon,one_mul,Trinomial.ortho hp hq]
  split_ifs with h
  · subst q; simp
  simp

theorem grad_step (N n p q : ℕ) [NeZero N] (a : ℂ) :
    grad N (n+1) p q a =
      grad N n p q a*(1-a*conj a/9) - grad N n (p+1) q a*(conj a/9) -
      grad N n p (q+1) a*(a/9) - grad N n (p+1) (q+1) a*(1/9) + drift N n p q a := by
  rw [grad,tot_step]
  simp only [grad,drift,Nat.cast_add,Nat.cast_one]
  ring

theorem drift_step (N n p q : ℕ) [NeZero N] (a : ℂ) :
    drift N (n+1) p q a =
      drift N n p q a*(1-a*conj a/9) - drift N n (p+1) q a*(conj a/9) -
      drift N n p (q+1) a*(a/9) - drift N n (p+1) (q+1) a*(1/9) := by
  unfold drift
  rw [tot_step,tot_step]
  ring

theorem parts (a : ℂ) (hp : n+1+p < N) (hq : n+1+q < N) :
    grad N (n+1) p q a = ((n:ℂ)+1)*drift N n p q a := by
  induction n generalizing p q with
  | zero =>
    rw [grad_step,grad_zero _ (by omega) (by omega),grad_zero _ (by omega) (by omega),
      grad_zero _ (by omega) (by omega),grad_zero _ (by omega) (by omega)]
    simp
  | succ n ih =>
    rw [grad_step,ih (by omega) (by omega),ih (by omega) (by omega),ih (by omega) (by omega),
      ih (by omega) (by omega),drift_step]
    push_cast
    ring

end Coil

end Kondo
