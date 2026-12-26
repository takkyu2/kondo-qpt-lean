module

public import Kondo.HubBack
public import Kondo.HubSingle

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

omit [Fintype X] in
theorem pair_as_read (v : View J F L) (q : Bool) (x y : X) (p : Tag)
    (f : Obs X) (W : List (Field X)) :
    v.pair q x y p f W = ∑ t, sg p t *
      read v q f W [(false,x,t),(true,y,flip p t)] := by
  have he : (fun Y => doubleWord (v.r.val q) x y p f (W++Y)) =
      ∑ t, sg p t • (fun Y => v.r.val q f (whole (false,x,t)::
        whole (true,y,flip p t)::(W++Y).map low)) := by
    ext Y
    simp only [doubleWord,Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
  rw [View.pair,he]
  simp only [map_sum,map_smul,smul_eq_mul]
  rfl

theorem pass_turn (v : View J F L) (q : Bool) (x y : X) (p : Tag)
    (f : Obs X) (W : List (Field X)) :
    (∑ t, sg p t * pass J (F-L) false x t (fun g => read v q g W) f [(true,y,flip p t)]) =
    ∑ z, (F-L) x z * ∑ i, J z i * cross p (axis i) *
      v.pair q z y (p+axis i) (addAt z (some i) f) W := by
  simp only [pass,orientKernel,Bool.false_eq_true,↓reduceIte,twist,Finset.mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun z _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  let G := fun s t => read v q (addAt z (some i) f) W [(false,z,s),(true,y,t)]
  calc
    _ = (F-L) x z * J z i * ∑ t, sg p t * (sg (axis i) (flip (axis i) t) *
        G (flip (axis i) t) (flip p t)) := by
      rw [Finset.mul_sum]
      exact sum_congr rfl fun t _ => by unfold G;ring
    _ = _ := by
      rw [turn,pair_as_read]
      unfold G
      ring

/-- The three response estimates needed to pass from high words to spin bounds. -/
structure Sharp (c : Rates X V) (π : X → V) (r u : ℝ) (v : View J F L) : Prop
    extends Stage c π r u v where
  join : ∀ {s : Spins π} {S : Finset V} {f : Obs X} {W : List (Field X)}
    {e m : ℝ}, 1 ≤ m → Bounded v s r e m → ∀ q, Good s S f → (-1:ℝ)^W.length = e →
    ∀ o x t p y b, |toss u (F-L) o x t (read v q f W) [(p,y,b)]| ≤
      m*r^W.length*vol S * (r^2/128)
  highEnd : ∀ {s : Spins π} {S : Finset V} {f : Obs X}, Bounded v s r (-1) 1 →
    ∀ q, Good s S f → ∀ o x t,
      |toss u (F-L) o x t (read v q f []) []| ≤ vol S*r*(min r c.δ/128)
  lowEnd : ∀ {s : Spins π} {f : Obs X}, Bounded v s r (-1) 1 → Good s ∅ f →
    ∀ q o x b, |toss u L o x b (read v q f []) []| ≤
      24*c.j*r*c.δ * ∑ y, |orientKernel L o x y|

theorem Ready.sharp (h : Ready c π r u v) (hk : 2000*|u| ≤ 24*c.j*c.δ) :
    Sharp c π r u v := by
  refine ⟨h.toStage,fun hm hu q hf hw => h.join hm hu q hf hw,?_,?_⟩
  · intro s S f hu q hf o x t
    simpa only [List.length_nil,pow_zero,one_mul] using
      h.odd_high (W := []) le_rfl (by norm_num) hu q hf (by simp [shade]) o x t
  intro s f hu hf q o x b
  have hp : 0 ≤ ∑ y, |orientKernel L o x y| := sum_nonneg fun _ _ => abs_nonneg _
  refine (h.odd_cost (W := []) le_rfl (by norm_num) hu q hf (by simp [shade])
    L (fun i y => |orientKernel L o i y|) o x b (fun _ => le_rfl)).trans ?_
  simp only [vol,card_empty,pow_zero,List.length_nil,one_mul]
  linarith only [mul_le_mul_of_nonneg_right hk (mul_nonneg h.pos.le hp)]

theorem Sharp.couple (h : Sharp c π r u v) (hm : 1 ≤ m)
    (hu : Bounded v s r e m) (q : Bool) (hf : Good s S f)
    (hw : (-1:ℝ)^W.length = e) (x y : X) (t b : Bool) :
    |read v q f W [(false,x,t),(true,y,b)] - ((if t=b then (F-L) x y else 0)*v.base q f W +
      pass J (F-L) false x t (fun g => read v q g W) f [(true,y,b)])| ≤
      m*r^W.length*vol S*(2*r^2) := by
  have he := h.law.front false x t q f W [(true,y,b)]
  simp only [remainder,cut_cons,cut_nil,sub_zero,kernel,pairing,diagonalSpin,Bool.false_eq_true,
    ↓reduceIte,smul_eq_mul,List.length_singleton,pow_one,neg_one_mul] at he
  have h₁ := h.one hm hu q hf hw true y b (false,x,t)
  have h₂ := h.join hm hu q hf hw false x t true y b
  have hr := h.pos
  have hv := vol_pos S
  have hm' := zero_le_one.trans hm
  rw [show read v q f W [] = v.base q f W from rfl,
    show read v q f ((false,x,t)::W) [(true,y,b)] =
      v.single q true y b f ((false,x,t)::W) from rfl] at he
  rw [abs_le] at h₁ h₂ ⊢
  constructor <;> linarith only [he,h₁,h₂,show 0 ≤ m*r^W.length*vol S*r^2 by positivity]

theorem Sharp.control (h : Sharp c π r u v) : Control v s r e := by
  intro m hm hu q W hw S f hf x y p
  rw [pair_as_read,← loop,← pass_turn,← sum_add_distrib,← sum_sub_distrib]
  simp only [← mul_add,← mul_sub]
  exact (abs_spin p (fun t => h.couple hm hu q hf hw x y t (flip p t))).trans_eq (by ring)

end Gas.Hub

end Kondo
