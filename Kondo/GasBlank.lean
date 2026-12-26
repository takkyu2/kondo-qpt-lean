module

public import Kondo.GasVacant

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

def occupiedSet (b : Config X Mark) := univ.filter fun x => b x ≠ none

theorem clear_lt {x : X} {b : Config X Mark} (h : b x ≠ none) :
    (occupiedSet (clear π (π x) b)).card < (occupiedSet b).card := by
  apply card_lt_card
  constructor
  · intro y hy
    exact mem_filter.mpr ⟨mem_univ _,fun he => (mem_filter.mp hy).2 (by simp [clear,he])⟩
  intro hu
  have ht := hu (mem_filter.mpr ⟨mem_univ x,h⟩)
  exact (mem_filter.mp ht).2 (clear_clean _ _ _ rfl)

theorem empty_uniq (h : Good s ∅ f) (k : Good s ∅ g) (hg : g (blank X Mark) = 1) :
    f = f (blank X Mark) • g := by
  ext b
  induction b using (measure (fun b : Config X Mark => (occupiedSet b).card)).wf.induction with
  | _ b ih =>
    by_cases hb : b = blank X Mark
    · simp [hb,hg]
    obtain ⟨x,hx⟩ := Function.ne_iff.mp hb
    rw [Pi.smul_apply,smul_eq_mul,h.local_at (π x) (notMem_empty _) b,
      k.local_at (π x) (notMem_empty _) b,ih _ (clear_lt (π := π) (x := x) hx),
      Pi.smul_apply,smul_eq_mul,mul_left_comm]

end Gas

end Kondo
