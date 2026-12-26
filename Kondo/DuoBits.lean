module

public import Kondo.SliceFlow

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Pulse

open Choi Fold

variable {T I : Type} [Fintype T] [Fintype I] [DecidableEq I] {o : T → ℕ}
    {A : Matrix I I ℝ} {C : T → Matrix I I ℝ} {t : ℝ} {i j : T}

def twoBit (i j : T) := flip i (singleBit j)

omit [Fintype T] in
theorem two_entry (h : i ≠ j) (k : T) :
    twoBit i j k = true ↔ k = i ∨ k = j := by
  by_cases hk : k=i
  · subst k; simp [twoBit,singleBit,flip_there h,down]
  by_cases ht : k=j
  · subst k; simp [twoBit,singleBit,flip_there hk,down]
  simp [twoBit,singleBit,down,hk,ht]

omit [Fintype T] in
theorem two_swap (h : i ≠ j) : twoBit i j = twoBit j i := flip_commute h _

omit [Fintype T] in
theorem two_live (h : i ≠ j) : twoBit i j ≠ down T := by
  intro he
  have hh := (two_entry h i).mpr (.inl rfl)
  simp [he,down] at hh

theorem two_sign (ho : Function.Injective o) (h : i ≠ j) :
    before o j (twoBit i j) = -before o i (twoBit i j) := by
  have hb (k : T) : before o k (down T) = 1 := by simp [before,down,sig]
  rcases lt_or_gt_of_ne (ho.ne h) with h'|h' <;>
    simp [twoBit,singleBit,before_flip,hb,h',not_lt.mpr h'.le]

theorem row_two (ho : Function.Injective o) (h : i ≠ j) (A : Matrix I I ℝ)
    (C : T → Matrix I I ℝ) :
    row I (twoBit i j) * record o A C = A * row I (twoBit i j) +
      before o i (twoBit i j) • (C i * row I (singleBit j) - C j * row I (singleBit i)) := by
  rw [row_record,sub_eq_add_neg,smul_add,smul_neg]
  congr 1
  rw [← add_sum_erase _ _ (mem_univ i),sum_eq_single_of_mem j (mem_erase.mpr ⟨h.symm,mem_univ _⟩)]
  · have h1 : flip i (twoBit i j) = singleBit j := flip_twice _ _
    have h2 : flip j (twoBit i j) = singleBit i := by rw [two_swap h]; exact flip_twice _ _
    simp [two_entry h,h1,h2,two_sign ho h]
  intro k hk hkj
  simp [two_entry h,(mem_erase.mp hk).1,hkj]

end Pulse

end Kondo
