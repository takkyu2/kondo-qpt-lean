module

public import Kondo.TablePacket
public import Kondo.GasSpins

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Gas

open Kondo.Flow

variable {X V : Type} {π : X → V} {U Z : V → Mono} {z : List X} {x : X}
  {b c : Config X Mark} {i : V}

theorem collect_at (π : X → V) (z : List X) (b : Config X Mark) (U : V → Mono)
    (i : V) : |(collect π z b U i).coeff| = |(U i).coeff| := by
  induction z generalizing U with
  | nil => rfl
  | cons x z ih =>
    rw [show collect π (x::z) b U = collect π z b (attachSlot π b U x) from rfl,ih]
    by_cases hi : i = π x <;> cases he : b x <;>
      simp [attachSlot,he,attach,hi,Function.update_of_ne]

theorem collect_local (hu : U i = Z i)
    (hb : ∀ y ∈ z, π y = i → b y = c y) :
    collect π z b U i = collect π z c Z i := by
  induction z generalizing U Z with
  | nil => exact hu
  | cons x z ih =>
    apply ih (U := attachSlot π b U x) (Z := attachSlot π c Z x) _
      (fun y hy => hb y (List.mem_cons_of_mem _ hy))
    by_cases hi : π x = i
    · subst i
      cases he : c x <;> simp [attachSlot,attach,hb x (by simp) rfl,he,hu]
    have hn := Ne.symm hi
    cases he : b x <;> cases h' : c x <;> simp [attachSlot,he,h',attach,hn,hu]

theorem collect_blank (π : X → V) (z : List X) (U : V → Mono) :
    collect π z (blank X Mark) U = U := by
  induction z with
  | nil => rfl
  | cons x z ih => exact ih

theorem collect_empty (hu : U i = Mono.one)
    (hb : ∀ y ∈ z, π y = i → b y = none) : collect π z b U i = Mono.one := by
  rw [collect_local (Z := U) (c := blank X Mark) rfl hb,collect_blank,hu]

theorem attach_tag (π : X → V) (U : V → Mono) (b : Config X Mark) (x : X) (i : V) :
    (attachSlot π b U x i).tag = (if π x = i then letter (b x) else 0) + (U i).tag := by
  by_cases hi : π x = i
  · subst i
    cases he : b x <;> simp [attachSlot,he,attach,letter,Mono.left]
  cases he : b x <;> simp [attachSlot,he,attach,hi,Ne.symm hi]

end Gas

end Kondo
