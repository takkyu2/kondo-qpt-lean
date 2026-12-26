module

public import Kondo.RouteTone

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

open Kondo.Cubic

variable {A : Cube m → ℝ} {v : Cube m → Z → ℝ} {z : Z}

theorem moment (he : ∀ y, Inside m y → τ (fun k => v k y) = start y)
    (hs : ∀ k y, stepOp 0 (v k) y = A k * v k y)
    (q : ℝ) (hn : n+r ≤ m) (hz : Inside r z) :
    τ (fun k => (A k+q)^n * v k z) = W q n z := by
  induction n generalizing r z with
  | zero =>
    simp only [pow_zero,one_mul,init]
    exact he z (fun a => (hz a).trans (by omega))
  | succ n ih =>
    have hx (k : Cube m) : (A k+q)^(n+1) * v k z =
        q*((A k+q)^n * v k z) + ∑ a, ((A k+q)^n * v k (z+E a) + (A k+q)^n * v k (z-E a)) := by
      have hv := hs k z
      rw [stepOp,zero_mul,zero_add] at hv
      simp only [← mul_add,← Finset.mul_sum,hv,pow_succ]
      ring
    rw [iter,stepOp]
    have hp (a : Axis) := ih (by omega : n+(r+1) ≤ m) (inside_step hz a).1
    have hm (a : Axis) := ih (by omega : n+(r+1) ≤ m) (inside_step hz a).2
    have hi := ih (by omega) hz
    unfold τ at *
    simp only [hx,sum_add_distrib,← Finset.mul_sum,add_div,mul_div_assoc,hi]
    simp only [Finset.mul_sum]
    rw [sum_comm (s := univ) (t := univ) (f := fun k a => (A k+q)^n * v k (z+E a)),
      sum_comm (s := univ) (t := univ) (f := fun k a => (A k+q)^n * v k (z-E a))]
    simp only [← hp,← hm,Finset.sum_div]

theorem zero_moment (q : ℝ) (hn : n ≤ m) :
    τ (fun k : Cube m => (CWalk.score k+q)^n) = W q n 0 := by
  have he := moment (v := @tone m) (fun _ hy => tone_avg hy) tone_step q hn (inside_zero 0)
  simpa only [tone,parity_zero,loc,zero_add,show castZ m 0 = 0 by ext; simp [castZ],
    co,char_zero,Complex.one_re,one_mul,mul_one] using he

end Routes

end Kondo
