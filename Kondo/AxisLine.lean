module

public import Kondo.AxisFactor

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Axis

open Real DOS Reverse Bloch Coil
open scoped ComplexConjugate

variable {N n m p q L : ℕ} [NeZero N] {h s d r t : ℝ} {u a z c w : ℂ}


def evenLine (N : ℕ) [NeZero N] (c : ℂ) (s : ℝ) (m : ℕ) :=
  ∑ i : ZMod N, conj (root i ^ m) / (den s (root i+c):ℂ)
def oddLine (N : ℕ) [NeZero N] (c : ℂ) (s : ℝ) (m : ℕ) :=
  ∑ i : ZMod N, conj (root i ^ m) * ((root i+c)/(den s (root i+c):ℂ))
def out (z : ℂ) (N m : ℕ) := z^m/(1-z^N)
def back (z : ℂ) (N m : ℕ) := (conj z)^(N-m)/(1-(conj z)^N)

theorem even_value (hs : 0 < s) (hm : m < N) (c : ℂ) :
    ↑(gap s ‖c‖)*evenLine N c s m =
      (N:ℂ)*(out (tilt s c) N m + back (tilt s c) N m) := by
  have ht := tilt_lt hs c
  rw [out,back,mul_add (N:ℂ),← forward ht hm,← backward ht hm,geomSum,
    evenLine,Finset.mul_sum,← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [← mul_add,← resolve (root_norm i) hs]
  ring

theorem odd_step (N m : ℕ) [NeZero N] (c : ℂ) (s : ℝ) :
    oddLine N c s (m+1) = evenLine N c s m + c*evenLine N c s (m+1) := by
  rw [oddLine,evenLine,evenLine,Finset.mul_sum,← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [pow_succ,map_mul]
  linear_combination conj (root i ^ m)/(den s (root i+c):ℂ) * (Radial.unit _ (root_norm i))

theorem odd_value (hs : 0 < s) (hm : m+1 < N) (c : ℂ) :
    ↑(gap s ‖c‖)*oddLine N c s (m+1) = (N:ℂ)*
      (↑(lead s ‖c‖)*out (tilt s c) N m +
       (c+conj (tilt s c))*back (tilt s c) N (m+1)) := by
  rw [odd_step,mul_add,mul_left_comm _ c,even_value hs hm,
    even_value hs (by omega : m<N),← leading]
  unfold out back
  rw [show N-m=N-(m+1)+1 by omega,pow_succ,pow_succ _ m]
  ring

end Axis

end Kondo
