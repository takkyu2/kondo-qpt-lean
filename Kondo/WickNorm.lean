module

public import Kondo.WickBall

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Wick

open Kondo.Flow

variable {I V : Type} [Fintype V] {C : I → I → ℝ}
  {b d r a t : ℝ} {x y : I} {A B W : List I} {G : List I → ℝ}

namespace Frame

variable (l : Frame V C b) (F : Family I V)

variable {F : Family I V} {K : Source I}

theorem Ball.push_bound (l : Frame V C b) (hf : Ball r a F) (A : List I) :
    Ball r ((b+r)^A.length*a) (l.push A F) := by
  induction A generalizing a F with
  | nil => simpa using hf
  | cons x A ih =>
    rw [push_cons,List.length_cons,pow_succ,mul_assoc]
    exact ih (hf.put_bound l x)

theorem Ball.sum_bound {D : Type} {Z : D → Family I V} {m : D → ℝ}
    (s : Finset D) (h : ∀ i ∈ s, Ball r (m i) (Z i)) :
    Ball r (∑ i ∈ s, m i) (∑ i ∈ s, Z i) := by
  induction s using Finset.induction_on with
  | empty =>
    intro w
    simp [size]
  | @insert i s hi ih =>
    rw [sum_insert hi,sum_insert hi]
    exact (h _ (mem_insert_self i s)).add (ih fun j hj => h _ (mem_insert_of_mem hj))

def fee (K : Source I) (s : ℝ) (x : I) := ∑ w ∈ K.support, |K.coeff x w| * s^w.length

theorem Ball.correction_bound (l : Frame V C b) (hf : Ball r a F) (K : Source I) (x : I) :
    Ball r (fee K (b+r) x * a) (l.correction K x F) := by
  rw [correction_apply,fee,Finset.sum_mul]
  apply sum_bound
  intro w _
  rw [mul_assoc]
  exact (hf.push_bound l w).scale _

theorem Ball.transfer_bound (l : Frame V C b) (hr : 0 ≤ r) (ha : 0 ≤ a)
    (hk : 2*b + fee K (b+r) x ≤ t) (hf : Ball r a F) :
    Ball r (t*a) (l.transfer K x F) := by
  rw [transfer_apply]
  refine Ball.mono hr (((hf.act_bound (l.dc x)).add
    (hf.act_bound (l.bc x))).add (hf.correction_bound l K x)) ?_
  linarith only [mul_le_mul_of_nonneg_right hk ha]

end Frame

end Wick

end Kondo
