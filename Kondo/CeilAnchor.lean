module

public import Kondo.CeilShrink

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Gas

open Kondo.Flow

open Kondo.Wick

variable {X V : Type} [Fintype X] {π : X → V} {J : X → Dir → ℝ}
  {F L : X → X → ℝ} {r d e a m T : ℝ} {s : Spins π} {S R B : Finset V}
  {f : Obs X} {p : Tag} {W : List (Field X)} {i : V} {t : V → ℝ}
  {v : View J F L}

variable {c : Rates X V}

def anchor (c : Rates X V) (s : Spins π) (i : V) (α : Tag)
    (S : Finset V) (f : Obs X) (T : ℝ) :=
  Good s S f ∧ (1 ≤ T ∨ ∃ B, i ∉ B ∧ S = {i} ∪ B ∧
    Charged π {i} α f ∧ toll c B i ≤ T)

theorem Stable.anchor_step (h : Stable c π r) (s : Spins π) (i : V) (α : Tag) :
    Charges π (anchor c s i α) (c.D i) := by
  rintro S f T ⟨hg,hd⟩ z u
  refine ⟨hg.add z _,?_⟩
  rcases hd with hm|⟨B,hd,rfl,hq,hR⟩
  · exact Or.inl (hm.trans (le_add_of_nonneg_right (h.D0 _ _)))
  by_cases hz : π z = i
  · rw [hz]
    exact Or.inl ((h.self i).trans (le_add_of_nonneg_left ((h.toll_pos _ _).le.trans hR)))
  refine Or.inr ⟨insert (π z) B,by simp [hd,Ne.symm hz],?_,
    hq.other z (by simp [hz]) _,(h.toll_insert _ _ _).trans (by gcongr)⟩
  simp [insert_comm]

theorem Good.first_anchor (hf : Good s ∅ f) (c : Rates X V) (x : X) (u : Dir) :
    anchor c s (π x) (axis u) {π x} (addAt x (some u) f) c.δ := by
  have hq : Charged π ∅ 0 f := fun b _ => by simp [totalTag]
  have he : Good s (∅ ∪ ∅) f := by simpa using hf
  have hc := hq.add he x (notMem_empty _) (some u)
  rw [zero_add] at hc
  exact ⟨hf.add x _,Or.inr ⟨∅,notMem_empty _,by simp,hc,by simp [toll]⟩⟩

theorem Fits.anchor_base (k : Fits c π r v) (hc : Control v s r (-1)) (hu : Bounded v s r (-1) 1)
    {α : Tag} (hα : α ≠ 0) (q : Bool) (hf : anchor c s i α S f T) (z : Field X) :
    |v.base q f [z]| ≤ r * vol S * T := by
  have hr := k.pos
  have := vol_pos S
  rcases hf with ⟨hg,hT|⟨B,hd,rfl,hq,hT⟩⟩
  · have hh := hu q (W := [z]) hg (by simp)
    simp only [List.length_singleton,pow_one,one_mul] at hh
    exact hh.trans (le_mul_of_one_le_right (by positivity) hT)
  have hh := k.pinned hc hu q (W := [z]) (disjoint_singleton_left.mpr hd) hg hα hq (by simp)
  simp only [List.length_singleton,pow_one,one_mul,price,sum_singleton] at hh
  exact hh.trans (by gcongr)

end Gas

end Kondo
