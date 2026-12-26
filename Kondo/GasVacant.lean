module

public import Kondo.GasRemove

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

variable {V : Type} [Fintype X] {π : X → V}
variable {s : Spins π} {S R B : Finset V} {f g : Obs X} {p : Tag} {i : V}

def vacant (x : X) (f : Obs X) : Obs X := fun b => if b x = none then f b else 0

omit [Fintype X] in
theorem vacant_add_used (x : X) (f : Obs X) : vacant x f + used x f = f := by
  ext b
  simp [vacant,used_apply]
  split <;> simp

theorem Good.vacant (h : Good s S f) {x : X} (hx : π x ∈ S) :
    Good s S (Gas.vacant x f) where
  norm b := by unfold Gas.vacant; split; exact h.norm _;simp
  local_at j hj b := by
    have hn : π x ≠ j := fun he => hj (he ▸ hx)
    have hb : clear π j b x = b x := by simp [clear,hn]
    rw [Gas.vacant,Gas.vacant,hb]
    split
    · exact h.local_at _ hj _
    rw [mul_zero]

theorem Charged.vacant (h : Charged π R p f) (x : X) :
    Charged π R p (Gas.vacant x f) := by
  intro b hb
  apply h
  exact fun hz => hb (by simp [Gas.vacant,hz])

def active (f : Obs X) : Finset X := univ.filter fun x => ∃ b, f b ≠ 0 ∧ b x ≠ none

theorem active_add {x : X} {m : Mark} (h : addAt x m f ≠ 0) :
    (active (addAt x m f)).card < (active f).card := by
  apply card_lt_card
  have he (b : Config X Mark) (hb : addAt x m f b ≠ 0) :
      b x = none ∧ f (Function.update b x (some m)) ≠ 0 := by
    rw [addAt_apply] at hb
    split at hb
    · exact ⟨by assumption,hb⟩
    exact (hb rfl).elim
  constructor
  · intro y hy
    obtain ⟨b,hb,hyb⟩ := (mem_filter.mp hy).2
    have hn : y ≠ x := fun h => hyb (h.symm ▸ (he b hb).1)
    exact mem_filter.mpr ⟨mem_univ _,_,(he b hb).2,by rwa [Function.update_of_ne hn]⟩
  intro hs
  obtain ⟨b,hb⟩ := Function.ne_iff.mp h
  have hx : x ∈ active f := mem_filter.mpr ⟨mem_univ _,_,(he b hb).2,by simp⟩
  obtain ⟨c,hc,hcx⟩ := (mem_filter.mp (hs hx)).2
  exact hcx (he c hc).1

end Gas

end Kondo
