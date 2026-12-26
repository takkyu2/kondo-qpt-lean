module

public import Kondo.HubFar
public import Kondo.HubCut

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

theorem Ready.pass_far (h : Ready c π r u v) (ha : 0 ≤ a) (q o : Bool)
    (x y : X) (t : Bool)
    (hi : ∀ z i, addAt z (some i) f ≠ 0 →
      |read v q (addAt z (some i) f) W ((o,z,flip (axis i) t)::A)| ≤
        a*vol (insert (π z) S)*(4096*r + 512*c.K z y)) :
    |pass J (F-L) o x t (fun g => read v q g W) f A| ≤
      a*vol S*(1024*r + 512*(c.K x y - c.H x y)) := by
  have hr := h.pos
  have hv := vol_pos S
  have hj := h.jp
  calc
    _ ≤ ∑ z, c.H x z * (3*c.j*(a*(4*vol S)*(4096*r + 512*c.K z y))) := by
      refine abs_outer (h.high o x) fun z => abs_dir_sg (h.exchange z)
        (fun i => abs_twist o (axis i) t) (fun i => ?_)
      have hk := h.K0 z y
      by_cases hn : addAt z (some i) f = 0
      · simp only [hn,show read v q 0 W ((o,z,flip (axis i) t)::A) = 0 by simp [read];exact map_zero v.test,abs_zero]
        positivity
      refine (hi z i hn).trans ?_
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (vol_insert _ _) ha) (by positivity)
    _ = a*vol S * (12*c.j*(∑ z, c.H x z)*(4096*r) +
        512*(12*c.j*(∑ z, c.H x z*c.K z y))) := by
      simp only [mul_add,Finset.mul_sum,Finset.sum_mul,← sum_add_distrib]
      exact sum_congr rfl fun _ _ => by ring
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      linarith only [mul_le_mul_of_nonneg_right (h.row x) hr.le,h.chain x y]

theorem Ready.separated (h : Ready c π r u v) (hm : 1 ≤ m)
    (hu : Bounded v s r e m) (q : Bool) (hf : Good s S f) (hw : (-1:ℝ)^W.length = e)
    (o : Bool) (x : X) (t : Bool) (hA : localWord y A) :
    |read v q f W ((o,x,t)::A)| ≤ m*r^W.length*vol S*(4096*r + 512*c.K x y) := by
  have hr := h.pos
  have hm' := zero_le_one.trans hm
  induction f using (measure (fun f : Obs X => (active f).card)).wf.induction
      generalizing x t S with
  | _ f ih =>
    have hv := vol_pos S
    have hp := h.pass_far (f := f) (S := S) (W := W) (A := A)
      (by positivity : 0 ≤ m*r^W.length) q o x y t
      (fun z i hn => ih _ (active_add hn) (hf.add z _) z _)
    have h₁ := h.contraction hm hu q hf hw o x t hA
    have h₂ := h.low_far hm hu q hf hw (o,x,t) hA.2.1 hA.2.2
    have h₃ := h.toss_far hm hu q hf hw o x t hA.2.1 hA.2.2
    have he := h.law.front o x t q f W A
    unfold remainder at he
    rw [abs_le] at hp h₁ h₂ h₃ ⊢
    have hh := h.H0 x y
    constructor <;> linarith only [hp,h₁,h₂,h₃,he,
      show 0 ≤ m*r^W.length*vol S*r by positivity,
      show 0 ≤ m*r^W.length*vol S*c.H x y by positivity]

end Gas.Hub

end Kondo
