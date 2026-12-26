module

public import Kondo.HubView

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

def shade (e : ℝ) (W : List (Field X)) := (-1:ℝ)^W.length * e

def part (e : ℝ) (v : View J F L) (q : Bool) (f : Obs X) (W A : List (Field X)) :=
  if (-1:ℝ)^A.length = shade e W then read v q f W A else 0

omit [Fintype X] in
theorem shade_abs (he : |e| = 1) (W : List (Field X)) : |shade e W| = 1 := by
  simp [shade,abs_mul,abs_pow,he]

omit [Fintype X] in
theorem shade_cons (e : ℝ) (z : Field X) (W : List (Field X)) :
    shade e (z::W) = -shade e W := by simp [shade,pow_succ]

omit [Fintype X] in
theorem shade_one (he : |e| = 1) : shade e W = 1 ↔ (-1:ℝ)^W.length = e := by
  have hh : e * e = 1 := by rw [← sq,← sq_abs,he,one_pow]
  constructor
  · intro h
    unfold shade at h
    have hp := congrArg (· * e) h
    simpa [mul_assoc,hh] using hp
  intro h
  rw [shade,h,hh]

omit [Fintype X] in
theorem part_skew (e : ℝ) (v : View J F L) (q : Bool) (f : Obs X) (W : List (Field X)) :
    Skew (part e v q f W) := by
  intro U A R
  simp only [part,List.length_append,add_comm A.length U.length,read_skew v q f W U A R]
  split <;> simp

omit [Fintype X] in
theorem part_rem (e : ℝ) (v : View J F L) (q : Bool) (f : Obs X) (W A : List (Field X))
    (z : Field X) :
    remainder (kernel (F-L)) (part e v q f W) z A =
      if (-1:ℝ)^A.length = -shade e W then remainder (kernel (F-L)) (read v q f W) z A else 0 := by
  have hh : cut (kernel (F-L)) z A (part e v q f W) =
      cut (kernel (F-L)) z A (fun B => if (-1:ℝ)^A.length = -shade e W then
        read v q f W B else 0) := by
    refine cut_congr fun B hB => ?_
    simp [part,← hB,pow_succ]
  simp only [remainder,hh]
  split
  · rename_i h
    simp [part,pow_succ,h]
  rename_i h
  have hn : ¬ -(-1:ℝ)^A.length = shade e W := fun hh => h (neg_eq_iff_eq_neg.mp hh)
  have hn' : cut (kernel (F-L)) z A (fun _ => 0: List (Field X) → ℝ) = 0 := by
    simpa using (cut_factor (kernel (F-L)) z A (fun _ => (1:ℝ)) 0)
  simp [part,pow_succ,hn,hn']

theorem Law.part_front (h : Law u v.r) (e : ℝ) (o : Bool) (x : X) (t : Bool) (q : Bool)
    (f : Obs X) (W A : List (Field X)) :
    remainder (kernel (F-L)) (part e v q f W) (o,x,t) A =
      -shade e W * part e v q f ((o,x,t)::W) A +
        pass J (F-L) o x t (fun g => part e v q g W) f A +
        toss u (F-L) o x t (part e v q f W) A := by
  rw [part_rem,h.front]
  by_cases hp : (-1:ℝ)^A.length = -shade e W
  · simp [part,pass,toss,cubic,pow_succ,hp,shade_cons]
  have hn : ¬ -(-1:ℝ)^A.length = shade e W := fun hh => hp (neg_eq_iff_eq_neg.mp hh)
  simp [part,pass,toss,cubic,pow_succ,hp,shade_cons,hn]

end Gas.Hub

end Kondo
