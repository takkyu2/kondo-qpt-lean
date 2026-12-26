module

public import Kondo.RouteSource
public import Kondo.CWalkValue
public import Kondo.CubicQpos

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

theorem cos_pair (k x y : Cube m) :
    co k (x+y)+co k (x-y) = 2*co k x * co k y := by
  simp only [co,sub_eq_add_neg,char_add,char_neg,Complex.mul_re,Complex.conj_re,Complex.conj_im]
  ring

def tone (k : Cube m) (z : Z) := parity z * co k (loc m 0 z)

theorem two_step (k : Cube m) (z : Z) (a : Axis) :
    tone k (z+E a) + tone k (z-E a) = -2*(root (k a)^2).re * tone k z := by
  have he : co k (delta (a,true) + delta (a,true)) = (root (k a)^2).re := by
    simp [co,char_add,char_delta,sq]
  rw [tone,tone,tone,(parity_step z a).1,(parity_step z a).2,(loc_step ..).1,(loc_step ..).2,
    add_assoc,sub_sub,← mul_add,cos_pair,he]
  ring

theorem tone_step (k : Cube m) (z : Z) : stepOp 0 (tone k) z = CWalk.score k * tone k z := by
  simp only [stepOp,zero_mul,zero_add,two_step,Fin.sum_univ_three,CWalk.score,CWalk.wave,
    Complex.neg_re,Complex.add_re]
  ring

theorem tone_avg {z : Z} (hz : Inside m z) :
    τ (fun k : Cube m => tone k z) = start z := by
  rw [τ,start]
  simp only [tone,← Finset.mul_sum,co_sum,loc_eq hz]
  split
  · subst z
    rw [parity_zero,one_mul,div_self (volume m).ne']
  rw [mul_zero,zero_div]

end Routes

end Kondo
