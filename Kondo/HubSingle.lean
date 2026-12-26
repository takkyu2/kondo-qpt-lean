module

public import Kondo.HubOdd

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Gas.Hub

open Kondo.Flow

open Kondo.Wick Kondo.Gas

variable {X V : Type} [Fintype X] {π : X → V} {J : X → Dir → ℝ}
  {F L K : X → X → ℝ} {u r e m a T : ℝ} {s : Spins π} {S : Finset V}
  {f : Obs X} {W A : List (Field X)} {v : View J F L} {c : Rates X V}
  {q o t : Bool} {x y : X} {B : Series X}

theorem Law.single (h : Law u v.r) (q o : Bool) (x : X) (t : Bool) (f : Obs X)
    (W : List (Field X)) :
    v.single q o x t f W =
      v.base q f ((o,x,t)::W) + v.source (F-L) q o x t f W +
      toss u (F-L) o x t (read v q f W) [] := by
  have he := h.front o x t q f W []
  rw [remainder,cut_nil,sub_zero,List.length_nil,pow_zero,one_mul] at he
  exact he

theorem Ready.odd_high (h : Ready c π r u v) (hm : 1 ≤ m) (he : |e| = 1)
    (hu : Bounded v s r e m) (q : Bool) (hf : Good s S f) (hw : shade e W = -1)
    (o : Bool) (x : X) (t : Bool) :
    |toss u (F-L) o x t (read v q f W) []| ≤
      m*r^W.length*vol S*r*(min r c.δ / 128) := by
  have h₁ := h.pos
  have hv := vol_pos S
  have hd := h.δp
  have hm' := zero_le_one.trans hm
  refine (h.odd_cost hm he hu q hf hw _ _ o x t (h.high o x)).trans ?_
  have hp : 0 ≤ m*r^W.length*vol S*r := by positivity
  linarith only [mul_le_mul_of_nonneg_right (h.smallU x) hp,
    mul_nonneg hp (le_min h₁.le hd.le)]

theorem Stage.spin_one (h : Stage c π r u v) (hm : 1 ≤ m)
    (hu : Bounded v s r e m) (q : Bool) (hf : Good s S f)
    (hw : (-1:ℝ)^W.length = e) (o : Bool) (x : X) (t : Bool) (z : Field X) :
    |v.source (F-L) q o x t f (z::W)| ≤ m*r^W.length*vol S*r^2*(3/4) := by
  have hr := h.pos
  have hv := vol_pos S
  have hm' := zero_le_one.trans hm
  have he : |e| = 1 := by rw [← hw];simp [abs_pow]
  have hs : shade e (z::W) = -1 := by rw [shade_cons,(shade_one he).mpr hw]
  calc
    _ ≤ ∑ y, c.H x y * (3*(c.j/4)*(m*r^W.length*vol S*r^2*48)) := by
      refine abs_outer (h.high o x) fun y => abs_dir_sg (h.j4 y)
        (fun i => abs_twist o (axis i) t) (fun i => ?_)
      have hb := h.odd (A := [(o,y,flip (axis i) t)]) hm he hu q (hf.add y (some i))
        hs (by simp)
      refine hb.trans ?_
      rw [List.length_cons,pow_succ,List.length_singleton,pow_one]
      linarith only [mul_le_mul_of_nonneg_left (vol_insert (π y) S)
        (show 0 ≤ m*r^W.length*r^2 by positivity)]
    _ ≤ _ := by
      rw [← Finset.sum_mul]
      linarith only [mul_le_mul_of_nonneg_right (h.row x)
        (show 0 ≤ m*r^W.length*vol S*r^2 by positivity)]

theorem Stage.one (h : Stage c π r u v) (hm : 1 ≤ m)
    (hu : Bounded v s r e m) (q : Bool) (hf : Good s S f)
    (hw : (-1:ℝ)^W.length = e) (o : Bool) (x : X) (t : Bool) (z : Field X) :
    |v.single q o x t f (z::W)| ≤ m*r^W.length*vol S*r^2*(15/8) := by
  have hr := h.pos
  have hv := vol_pos S
  have hm' := zero_le_one.trans hm
  have he : |e| = 1 := by rw [← hw];simp [abs_pow]
  have hs : shade e (z::W) = -1 := by rw [shade_cons,(shade_one he).mpr hw]
  have hb := h.odd_cost hm he hu q hf hs _ _ o x t (h.high o x)
  rw [List.length_cons,pow_succ] at hb
  rw [h.law.single]
  refine (abs_add_le _ _).trans ((add_le_add ((abs_add_le _ _).trans
    (add_le_add (hu.two hw q hf (o,x,t) z) (h.spin_one hm hu q hf hw o x t z))) hb).trans ?_)
  linarith only [mul_le_mul_of_nonneg_right (h.interaction x)
    (show 0 ≤ m*r^W.length*vol S*r^2 by positivity)]

end Gas.Hub

end Kondo
