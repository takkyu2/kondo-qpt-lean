module

public import Kondo.GasVertex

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

variable {V : Type} [Fintype X] [Fintype V] {π : X → V}

def clear (π : X → V) (i : V) (b : Config X Mark) : Config X Mark :=
  fun x => if π x = i then none else b x

def letter : Option Mark → Tag
  | none => 0
  | some p => spinTag p

def grade (π : X → V) (i : V) (b : Config X Mark) :=
  ∑ x, if π x = i then letter (b x) else 0

def totalTag (π : X → V) (R : Finset V) (b : Config X Mark) :=
  ∑ i ∈ R, grade π i b

def Charged (π : X → V) (R : Finset V) (p : Tag) (f : Obs X) :=
  ∀ b, f b ≠ 0 → totalTag π R b = p

omit [Fintype X] [Fintype V] in
theorem clear_comm (i j : V) (b : Config X Mark) :
    clear π i (clear π j b) = clear π j (clear π i b) := by
  ext x
  simp only [clear]; split_ifs <;> rfl

omit [Fintype X] [Fintype V] in
theorem clear_clean (i : V) (b : Config X Mark) (x : X) (h : π x = i) :
    clear π i b x = none := by simp [clear,h]

omit [Fintype X] [Fintype V] in
theorem clear_update (i : V) (b : Config X Mark) (x : X) (p : Mark) (h : π x ≠ i) :
    clear π i (Function.update b x (some p)) =
      Function.update (clear π i b) x (some p) := by
  ext y
  by_cases k : y = x
  · subst y; simp [clear,h]
  simp [clear,k,Function.update_of_ne]

omit [Fintype V] in
theorem grade_clear (i j : V) (b : Config X Mark) :
    grade π j (clear π i b) = if j = i then 0 else grade π j b := by
  by_cases h : j = i
  · subst j; rw [ite_eq_left rfl]
    apply sum_eq_zero
    intro x _
    by_cases k : π x = i <;> simp [clear,k,letter]
  rw [ite_eq_right h]
  apply sum_congr rfl
  intro x _
  by_cases k : π x = j
  · simp [clear,k,h]
  simp [k]

omit [Fintype V] in
theorem grade_update (i : V) (b : Config X Mark) (x : X) (p : Mark)
    (h : b x = none) :
    grade π i (Function.update b x (some p)) =
      grade π i b + if π x = i then spinTag p else 0 := by
  unfold grade
  rw [← sum_erase_add _ _ (mem_univ x),← sum_erase_add (f := fun y =>
    if π y = i then letter (b y) else 0) _ (mem_univ x)]
  simp only [h,Function.update_self,letter,ite_self,add_zero]
  congr 1
  exact sum_congr rfl fun y hy => by rw [Function.update_of_ne (mem_erase.mp hy).1]

omit [Fintype V] in
theorem total_update {R : Finset V} {b : Config X Mark} {x : X} (p : Mark)
    (h : b x = none) (k : π x ∈ R) :
    totalTag π R (Function.update b x (some p)) = totalTag π R b + spinTag p := by
  simp only [totalTag,grade_update _ _ _ _ h,sum_add_distrib]
  simp [k]

end Gas

end Kondo
