module

public import Kondo.HubReturn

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

theorem Ready.flipped (h : Ready c π r u v) (hm : 1 ≤ m)
    (hu : Bounded v s r e m) (q : Bool) (hf : Good s S f)
    (hw : (-1:ℝ)^W.length = e) (o : Bool) (x : X) (t : Bool) (hA : localWord y A) :
    |read v q f W (A++[(o,x,t)])| ≤ m*r^W.length*vol S*(4096*r + 512*c.K x y) := by
  have hp := read_skew v q f W A [(o,x,t)] []
  simp only [List.append_nil,List.singleton_append,List.length_singleton,mul_one,hA.2.2,
    neg_one_mul] at hp
  rw [hp,abs_neg]
  exact h.separated hm hu q hf hw o x t hA

theorem Ready.join (h : Ready c π r u v) (hm : 1 ≤ m)
    (hu : Bounded v s r e m) (q : Bool) (hf : Good s S f)
    (hw : (-1:ℝ)^W.length = e) (o : Bool) (x : X) (t p : Bool) (y : X) (b : Bool) :
    |toss u (F-L) o x t (read v q f W) [(p,y,b)]| ≤
      m*r^W.length*vol S * (r^2/128) := by
  let a := m*r^W.length*vol S
  have hr := h.pos
  have hv := vol_pos S
  have h0 := zero_le_one.trans hm
  have ha : 0 ≤ a := by unfold a; positivity
  refine (abs_toss _ _ o x t _ _ (fun z => 8192*a*(r+c.K y z)) (h.high o x)
    (fun z => ?_)).trans ?_
  · have h₁ := h.flipped (A := [(o,z,t)]) (y := z) hm hu q hf hw p y b
      (by norm_num [localWord])
    have h₂ := h.flipped (A := cubic o z t) (y := z) hm hu q hf hw p y b
      (by norm_num [localWord,cubic])
    rw [List.singleton_append] at h₁
    change |read v q f W _| ≤ a*(4096*r + 512*c.K y z) at h₁ h₂
    linarith only [h₁,h₂,mul_nonneg ha hr.le,mul_nonneg ha (h.K0 y z)]
  have he : |u| * (∑ z, c.H x z * (8192*a*(r+c.K y z))) =
      8192*a*(r * (|u| * ∑ z, c.H x z) + |u| * ∑ z, c.H x z*c.K y z) := by
    simp only [mul_add,Finset.mul_sum,← sum_add_distrib]
    exact sum_congr rfl fun _ _ => by ring
  rw [he]
  have hi := (h.smallU x).trans (div_le_div_of_nonneg_right (min_le_left _ _) (by norm_num))
  change _ ≤ a * (r^2/128)
  linarith only [mul_le_mul_of_nonneg_left hi (mul_nonneg ha hr.le),
    mul_le_mul_of_nonneg_left (h.back x y) ha,mul_nonneg ha (sq_nonneg r)]

end Gas.Hub

end Kondo
