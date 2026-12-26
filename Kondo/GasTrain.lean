module

public import Kondo.GasTrail

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Gas

open Kondo.Flow

open Kondo.Wick

variable {X P I M : Type}

variable [Fintype X] {J : X → Dir → ℝ} {φ : X → ℝ} {F L : X → X → ℝ}
  {A B : Series X} {s : List X}

theorem Balance.train (h : Balance J F L A) (x y : X) (p : Tag)
    (f : Obs X) (W : List (Field X)) :
    doubleWord A x y p f W =
      -(∑ t, sg p t * A f (whole (true,y,flip p t)::low (false,x,t)::W.map low)) +
      (if p = 0 then 2 else 0) * (F-L) x y * project A f W +
      ∑ z, (F-L) x z * ∑ a, J z a * cross p (axis a) *
        doubleWord A z y (p+axis a) (addAt z (some a) f) W := by
  rw [doubleWord]
  simp only [h.double,mul_add,mul_neg,sum_add_distrib,sum_neg_distrib]
  rw [loop,follow]

omit [Fintype X] in
theorem vertex_double (k : SkewState A) (J : X → Dir → ℝ) (x : X)
    (f : Obs X) (W : List (Field X)) :
    vertexOp J x A f (W.map low) =
      -∑ a, J x a * doubleWord A x x (axis a) (addAt x (some a) f) W := by
  rw [vertex_at,← sum_neg_distrib]
  refine sum_congr rfl fun a _ => ?_
  unfold doubleWord
  rw [← mul_neg,← sum_neg_distrib]
  refine congrArg (_ * ·) (sum_congr rfl fun s _ => ?_)
  rw [(k _).pair,mul_neg]

omit [Fintype X] in
theorem BaseResponse.occupied (r : BaseResponse J F L) (q : Bool) (x : X)
    (f : Obs X) (W : List (Field X)) :
    project (r.val q) (used x f) W =
      r.field q x * project (r.val true) (addAt x none f) W -
      ∑ a, J x a * doubleWord (r.val q) x x (axis a) (addAt x (some a) f) W := by
  rw [project,r.slot,Pi.add_apply,Pi.smul_apply,smul_eq_mul,vertex_double (r.skew q),
    sub_eq_add_neg]
  rfl

end Gas

end Kondo
