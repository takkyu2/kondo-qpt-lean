module

public import Kondo.CenterConditions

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
  {D : Module.End ℝ (List (Field X) → ℝ)} {ε k M l b α β : ℝ}
  {G : List (Field X) → ℝ} {C : Field X → Field X → ℝ}
  {p : Routes X} {d : Tariff r} {h : Pack s}
  {U : Pack s → List (Field X) → ℝ} {z : X}
  {P : X → Routes X}

theorem Half.empty (k : Half c π r u v) (hc : Budget c P r u b)
    (hu : Bounded v s r (-1) 1) (q : Bool) (hf : Good s S f)
    (o : Bool) (z : X) (t : Bool) :
    |centered o z t (read v q f []) []| ≤ vol S*r*(2^30*b) := by
  let h : Pack s := ⟨q,S,f,[],hf⟩
  have hh := (k.triple hc le_rfl (by norm_num) hu o z t).empty h
  norm_num [value,Pack.val,part,Pack.w,centered,triple_at,h,mass,Tariff.base,triplePay,shade] at hh ⊢
  exact hh.trans_eq (by ring)

theorem Half.one (k : Half c π r u v) (hc : Budget c P r u b)
    (hm : 1 ≤ m) (hu : Bounded v s r e m) (q : Bool) (hf : Good s S f)
    (hw : (-1:ℝ)^W.length = e) (o : Bool) (z : X) (t j : Bool) (y : X) (l : Bool) :
    |centered o z t (read v q f W) [(j,y,l)]| ≤ m*r^W.length*vol S *
      (12*2^30*(b*r^2 + b*(P z).single y + (P z).both y)) := by
  let h : Pack s := ⟨q,S,f,W,hf⟩
  have he : |e| = 1 := by rw [← hw]; simp [abs_pow]
  have ht := (shade_one he).mpr hw
  have hh := (k.triple hc hm he hu o z t h).bound [(j,y,l)]
  norm_num [Pack.val,part,Pack.w,centered,triple_at,h,mass,Tariff.base,triplePay,
    Tariff.atWord,Routes.sum₂_cons,ht] at hh ⊢
  exact hh.trans_eq (by ring)

theorem Half.join (k : Half c π r u v) (hc : Budget c P r u b)
    (hm : 1 ≤ m) (hu : Bounded v s r e m) (q : Bool) (hf : Good s S f)
    (hw : (-1:ℝ)^W.length = e) (o : Bool) (x : X) (t j : Bool) (y : X) (l : Bool) :
    |toss u (F-L) o x t (read v q f W) [(j,y,l)]| ≤ m*r^W.length*vol S * (r^2/128) := by
  have hr := k.pos
  have hv := vol_pos S
  have hm' := zero_le_one.trans hm
  refine (centered_toss _ _ _ _ _ _ _ _ (k.high o x)
    (fun z => k.one hc hm hu q hf hw o z t j y l)).trans ?_
  refine Eq.trans_le ?_ (mul_le_mul_of_nonneg_left (hc.back x y)
    (show 0 ≤ m*r^W.length*vol S by positivity))
  simp only [Finset.mul_sum]
  exact sum_congr rfl fun _ _ => by ring

end Gas.Hub

end Kondo
