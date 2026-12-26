module

public import Kondo.HubPass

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

theorem Stage.cycle (h : Stage c π r u v) (hm : 1 ≤ m) (he : |e| = 1)
    (M : ℝ) (hM : 1 ≤ M)
    (hi : ∀ d : Pack s, Noise.Test (kernel (F-L)) 4 8 (M*d.w r e m) (d.val v e))
    (d : Pack s) (z : Field X) :
    Noise.Test (kernel (F-L)) 4 8 ((1+(M-1)/2) * d.w r e m * 8)
      (remainder (kernel (F-L)) (d.val v e) z) := by
  obtain ⟨o,x,t⟩ := z
  have hm' := zero_le_one.trans hm
  have hp := d.w_pos h.pos hm' e
  have hM' := zero_le_one.trans hM
  have ha : 0 ≤ M*d.w r e m := by positivity
  have hp' := h.pass_test (C := kernel (F-L)) (f := d.obs)
    (G := fun g => part e v d.tag g d.tail) o x t ha
    (fun y i => (hi (d.mark y i)).mono (by norm_num) (by norm_num) (by
      linarith only [mul_le_mul_of_nonneg_left (d.mark_le h.pos hm' e y i) hM']))
  have hu := h.toss_test o x t ha (hi d)
  have hl := test_mul (c := -shade e d.tail) (b := M*d.w r e m) (hi (d.push (o,x,t)))
    (by rw [abs_neg,shade_abs he,one_mul]
        exact mul_le_mul_of_nonneg_left (d.push_le h.pos h.r1 hm' e _) hM')
  have H := test_add (test_add hl hp') hu
  have hh : remainder (kernel (F-L)) (d.val v e) (o,x,t) =
      fun A => -shade e d.tail * (d.push (o,x,t)).val v e A +
        pass J (F-L) o x t (fun g => part e v d.tag g d.tail) d.obs A +
        toss u (F-L) o x t (d.val v e) A :=
    funext fun A => h.law.part_front e o x t d.tag d.obs d.tail A
  rw [hh]
  exact H.mono (by norm_num) (by norm_num)
    (by linarith only [mul_le_mul_of_nonneg_right (h.fee x) ha,ha,hp])

theorem Stage.close (h : Stage c π r u v) (hm : 1 ≤ m) (he : |e| = 1)
    (hu : Bounded v s r e m) (d : Pack s) :
    Noise.Test (kernel (F-L)) 4 8 (d.w r e m) (d.val v e) :=
  h.noisy.close (pairing_skew _) (fun k => part_skew e v k.tag k.obs k.tail)
    (by norm_num) (fun k => k.w_pos h.pos (zero_le_one.trans hm) e)
    (Pack.rough v s h.pos h.r1 hm e)
    (fun k => k.empty h.pos (zero_le_one.trans hm) he hu) (h.cycle hm he) d

theorem Stage.read_bound (h : Stage c π r u v) (hm : 1 ≤ m) (he : |e| = 1)
    (hu : Bounded v s r e m) (q : Bool) (hf : Good s S f)
    (hA : (-1:ℝ)^A.length = shade e W) :
    |read v q f W A| ≤ m * mass r e W * vol S * 12^A.length := by
  let d : Pack s := ⟨q,S,f,W,hf⟩
  have hb := (h.close hm he hu d).bound A
  simpa only [d,Pack.val,part,hA,↓reduceIte,Pack.w,show (4:ℝ)+8 = 12 by norm_num] using hb

end Gas.Hub

end Kondo
