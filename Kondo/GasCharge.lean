module

public import Kondo.GasSpins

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

theorem Charged.add (h : Charged π R p f) (hf : Good s (R ∪ B) f) (x : X)
    (hx : π x ∉ B) (m : Mark) : Charged π (insert (π x) R) (p+spinTag m) (addAt x m f) := by
  intro b hb
  rw [addAt_apply] at hb
  split at hb
  · rename_i h0
    have he := Charged.extend_zero (i := π x) (h _ hb) (fun hr =>
      hf.local_at.closed (show π x ∉ R ∪ B by simp [hr,hx]) hb)
    rw [total_update m h0 (mem_insert_self _ R)] at he
    rw [← he,add_assoc,tag_self,add_zero]
  exact (hb rfl).elim

theorem Charged.other (h : Charged π R p f) (x : X) (hx : π x ∉ R) (m : Mark) :
    Charged π R p (addAt x m f) := by
  intro b hb
  rw [addAt_apply] at hb
  split at hb
  · rename_i h0
    refine Eq.trans ?_ (h _ hb)
    apply sum_congr rfl
    intro j hj
    have hn : π x ≠ j := fun he => hx (he.symm ▸ hj)
    rw [grade_update _ _ _ _ h0,ite_eq_right hn,add_zero]
  exact (hb rfl).elim

def resetSite (s : Spins π) (i : V) (f : Obs X) : Obs X :=
  fun b => s.τ i b * f (clear π i b)

theorem Good.resetSite (h : Good s S f) (i : V) :
    Good s (S.erase i) (Gas.resetSite s i f) where
  norm b := by
    rw [Gas.resetSite,abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) (s.norm _ _)).trans (h.norm _)
  local_at j hj b := by
    by_cases he : j = i
    · subst j
      have h0 := s.empty i (clear π i b) (fun x hx => clear_clean _ _ _ hx)
      have hk : clear π i (clear π i b) = clear π i b := by ext x; simp [clear]
      simp [Gas.resetSite,h0,hk]
    have hn : j ∉ S := fun hm => hj (mem_erase.mpr ⟨he,hm⟩)
    have eq (i j : V) (hne : i ≠ j) : s.τ i (clear π j b) = s.τ i b :=
      s.local_at i _ _ fun x hx => by simp [clear,hx,hne]
    rw [Gas.resetSite,Gas.resetSite,h.local_at j hn (clear π i b),eq _ _ he,
      eq _ _ (Ne.symm he),clear_comm,mul_left_comm]

end Gas

end Kondo
