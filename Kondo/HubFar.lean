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

theorem Ready.toss_far (h : Ready c π r u v) (hm : 1 ≤ m)
    (hu : Bounded v s r e m) (q : Bool) (hf : Good s S f)
    (hw : (-1:ℝ)^W.length = e) (o : Bool) (x : X) (t : Bool)
    (hl : A.length ≤ 3) (hp : (-1:ℝ)^A.length = -1) :
    |toss u (F-L) o x t (read v q f W) A| ≤ m*r^W.length*vol S*r := by
  have hr := h.pos
  have hv := vol_pos S
  have h0 := zero_le_one.trans hm
  have hM : 0 ≤ m*r^W.length*vol S := by positivity
  refine (abs_toss (F-L) c.H o x t _ A (fun _ => 2^22*(m*r^W.length*vol S))
    (h.high o x) (fun y => ?_)).trans ?_
  · have h₁ : |read v q f W ((o,y,t)::A)| ≤ m*r^W.length*vol S*12^4 := by
      refine (h.even hm hu q hf hw (by simp [pow_succ,hp])).trans ?_
      exact mul_le_mul_of_nonneg_left
        (pow_le_pow_right₀ (by norm_num) (by simp;omega)) hM
    have h₂ : |read v q f W (cubic o y t ++ A)| ≤ m*r^W.length*vol S*12^6 := by
      refine (h.even hm hu q hf hw (by norm_num [cubic,pow_succ,hp])).trans ?_
      exact mul_le_mul_of_nonneg_left
        (pow_le_pow_right₀ (by norm_num) (by simp [cubic];omega)) hM
    linarith only [h₁,h₂,hM]
  rw [← Finset.sum_mul]
  have he := (h.smallU x).trans (div_le_div_of_nonneg_right (min_le_left _ _) (by norm_num))
  linarith only [mul_le_mul_of_nonneg_right he hM]

theorem Ready.low_far (h : Ready c π r u v) (hm : 1 ≤ m)
    (hu : Bounded v s r e m) (q : Bool) (hf : Good s S f)
    (hw : (-1:ℝ)^W.length = e) (z : Field X)
    (hl : A.length ≤ 3) (hp : (-1:ℝ)^A.length = -1) :
    |(-1:ℝ)^A.length * read v q f (z::W) A| ≤ m*r^W.length*vol S*(1728*r) := by
  have hr := h.pos
  have hv := vol_pos S
  have h0 := zero_le_one.trans hm
  have he : |e| = 1 := by rw [← hw];simp [abs_pow]
  have hs : shade e (z::W) = -1 := by rw [shade_cons,(shade_one he).mpr hw]
  rw [hp,neg_one_mul,abs_neg]
  refine (h.odd hm he hu q hf hs hp).trans ?_
  rw [List.length_cons,pow_succ]
  have h₁ := pow_le_pow_right₀ (show (1:ℝ) ≤ 12 by norm_num) hl
  have h₂ := mul_le_mul h.r1 h₁ (by positivity) zero_le_one
  linarith only [mul_le_mul_of_nonneg_left h₂ (show 0 ≤ m*r^W.length*vol S*r by positivity)]

end Gas.Hub

end Kondo
