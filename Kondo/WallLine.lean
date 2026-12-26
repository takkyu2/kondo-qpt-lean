module

public import Kondo.AllCuts
public import Kondo.CubeOrbit

@[expose] public section

noncomputable section

open Classical Matrix Finset
open scoped Matrix

namespace Kondo

namespace Mirror

variable {m : ℕ} {t b : Period m} {x y : Cube m} {a : Axis}

def inside (t : Period m) := t.val < 2*m+3

def invert (t : Period m) : Period m := -1-t

theorem inv_val (t : Period m) : (invert t).val = 4*m+5 - t.val := by
  have hh : (-1 : Period m).val = 4*m+5 := ZMod.val_neg_one _
  have ht : t.val < 4*m+6 := ZMod.val_lt _
  rw [invert,ZMod.val_sub (by omega),hh]

theorem inv_out (t : Period m) : inside (invert t) ↔ ¬inside t := by
  rw [inside,inside,inv_val]
  omega

@[simp] theorem inv_sq (t : Period m) : invert (invert t) = t := by
  unfold invert
  abel

theorem fall (ht : inside t) (s : Bool)
    (hx : ¬ inside (t + if s then 1 else -1)) :
    t + (if s then 1 else -1) = invert t ∧ stagger t = 1 := by
  unfold inside at ht hx
  have h1 : (1 : Period m).val = 1 :=
    (ZMod.val_one_eq_one_mod _).trans (Nat.mod_eq_of_lt (by omega))
  cases s
  · simp only [Bool.false_eq_true,↓reduceIte,← sub_eq_add_neg] at hx ⊢
    by_cases h : 1 ≤ t.val
    · rw [ZMod.val_sub (h1.trans_le h)] at hx
      omega
    have h0 : t = 0 := (ZMod.val_eq_zero _).mp (by omega)
    simp [h0,stagger,invert]
  simp only [↓reduceIte] at hx ⊢
  have hh : (t+1).val = t.val + 1 := by rw [ZMod.val_add_of_lt (by omega),h1]
  constructor
  · apply ZMod.val_injective
    rw [inv_val]
    omega
  simp [stagger,show t.val % 2 = 0 by omega]

theorem paired_of_flip {V : Type} (f : V → V) (u : V → Prop)
    (hf : Function.Involutive f) (hu : ∀ i, u (f i) ↔ ¬ u i) :
    Function.Bijective (Sum.elim (Subtype.val : Subtype u → V) (f ∘ (Subtype.val : Subtype u → V))) := by
  constructor
  · intro i j h
    rcases i with i|i <;> rcases j with j|j
    · exact congrArg Sum.inl (Subtype.ext h)
    · have hi : u (f j.val) := (show i.val = f j.val from h) ▸ i.property
      exact False.elim ((hu _).mp hi j.property)
    · have hi : u (f i.val) := (show f i.val = j.val from h).symm ▸ j.property
      exact False.elim ((hu _).mp hi i.property)
    exact congrArg Sum.inr (Subtype.ext (hf.injective h))
  intro i
  by_cases h : u i
  · exact ⟨.inl ⟨i,h⟩,rfl⟩
  exact ⟨.inr ⟨f i,(hu _).mpr h⟩,hf _⟩

end Mirror

end Kondo
