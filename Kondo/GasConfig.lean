module

public import Kondo.WickMap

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

/-- At most one spin vertex is selected in each slot. -/
abbrev Config (X P : Type) := X → Option P
abbrev Test (X P : Type) := Config X P → ℝ
abbrev State (X P I : Type) := Test X P →ₗ[ℝ] List I → ℝ

def blank (X P : Type) : Config X P := fun _ => none

/-- Insert only in an empty slot, so iterating at the same slot gives zero. -/
def addAt (x : X) (p : P) : Test X P →ₗ[ℝ] Test X P where
  toFun f b := if b x = none then f (Function.update b x (some p)) else 0
  map_add' f g := by ext b; simp only [Pi.add_apply]; split <;> simp
  map_smul' r f := by ext b; simp only [Pi.smul_apply,RingHom.id_apply]; split <;> simp

def used (x : X) : Test X P →ₗ[ℝ] Test X P where
  toFun f b := if b x = none then 0 else f b
  map_add' f g := by ext b; simp only [Pi.add_apply]; split <;> simp
  map_smul' r f := by ext b; simp only [Pi.smul_apply,RingHom.id_apply]; split <;> simp

theorem addAt_apply (x : X) (p : P) (f : Test X P) (b : Config X P) :
    addAt x p f b = if b x = none then f (Function.update b x (some p)) else 0 := rfl

theorem used_apply (x : X) (f : Test X P) (b : Config X P) :
    used x f b = if b x = none then 0 else f b := rfl

@[simp] theorem twice (x : X) (p q : P) (f : Test X P) :
    addAt x p (addAt x q f) = 0 := by
  ext b
  simp [addAt_apply]

theorem commute (x y : X) (p q : P) (f : Test X P) :
    addAt x p (addAt y q f) = addAt y q (addAt x p f) := by
  by_cases h : x = y
  · subst y; simp
  ext b
  simp only [addAt_apply,Function.update_of_ne h,Function.update_of_ne (Ne.symm h)]
  rw [Function.update_comm h]
  split_ifs <;> rfl

@[simp] theorem add_used (x : X) (p : P) (f : Test X P) :
    addAt x p (used x f) = addAt x p f := by
  ext b
  simp [addAt_apply,used_apply]

theorem other_used {x y : X} (h : x ≠ y) (p : P) (f : Test X P) :
    addAt x p (used y f) = used y (addAt x p f) := by
  ext b
  simp only [addAt_apply,used_apply,Function.update_of_ne (Ne.symm h)]
  split_ifs <;> rfl

end Gas

end Kondo
