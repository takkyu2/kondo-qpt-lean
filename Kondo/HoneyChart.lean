module

public import Kondo.PanelWall
public import Kondo.LiftWall
public import Kondo.HoneyOrbit

@[expose] public section

noncomputable section

open Classical Matrix Finset

namespace Kondo

namespace Mirror

variable {m n h : ℕ} {r : Period m} {x y : Panel m n}

abbrev Fringe (h n : ℕ) := Fin h × ZMod (n+3)
abbrev Frame (m h n : ℕ) := Panel m n ⊕ (Bool × Fringe h n)

def cell (s : Bool) (r q : ZMod (n+3)) : Honey n :=
  (s,q,r-q-(if s then 1 else 0))

theorem cell_eq {s t : Bool} {u v q k : ZMod (n+3)} :
    cell s u q = cell t v k ↔ s = t ∧ u = v ∧ q = k := by
  simp only [cell,Prod.mk.injEq]
  constructor
  · rintro ⟨rfl,rfl,h⟩
    exact ⟨rfl,sub_left_inj.mp (sub_left_inj.mp h),rfl⟩
  rintro ⟨rfl,rfl,rfl⟩
  exact ⟨rfl,rfl,rfl⟩

def baseline (s : Bool) (r : Period m) : ZMod (n+3) :=
  (↑(r.val/2) : ZMod (n+3)) - (if s ∧ r.val%2 = 0 then 1 else 0)

def place (x : Panel m n) : Honey n :=
  cell x.1 x.2.1.val (x.2.2 + baseline x.1 x.2.1)

def lay (m : ℕ) (x : Bool × Fringe h n) : Honey n :=
  cell x.1 (↑(4*m+6+x.2.1.val)) x.2.2

def putDown : Frame m h n → Honey n := Sum.elim place (lay m)

theorem place_inj (hn : n+3 = 4*m+6+h) : Function.Injective (@place m n) := by
  rintro ⟨s,r,q⟩ ⟨t,u,k⟩ he
  obtain ⟨rfl,he',ht⟩ := cell_eq.mp he
  have hv := congrArg ZMod.val he'
  have hr : r.val < 4*m+6 := ZMod.val_lt _
  have hu : u.val < 4*m+6 := ZMod.val_lt _
  change (r.val : ZMod (n+3)).val = (u.val : ZMod (n+3)).val at hv
  rw [ZMod.val_natCast_of_lt (by omega),ZMod.val_natCast_of_lt (by omega)] at hv
  obtain rfl := ZMod.val_injective _ hv
  simpa using ht

theorem lay_inj (hn : n+3 = 4*m+6+h) : Function.Injective (lay m : Bool × Fringe h n → Honey n) := by
  rintro ⟨s,r,q⟩ ⟨t,u,k⟩ he
  obtain ⟨rfl,he',rfl⟩ := cell_eq.mp he
  have hv := congrArg ZMod.val he'
  change ((4*m+6+r.val : ℕ) : ZMod (n+3)).val = ((4*m+6+u.val : ℕ) : ZMod (n+3)).val at hv
  rw [ZMod.val_natCast_of_lt (by omega),ZMod.val_natCast_of_lt (by omega)] at hv
  have : r = u := Fin.ext (by omega)
  simp [this]

theorem place_ne_lay (hn : n+3 = 4*m+6+h) (x : Panel m n) (y : Bool × Fringe h n) :
    place x ≠ lay m y := by
  intro he
  have hv := congrArg ZMod.val (cell_eq.mp he).2.1
  have hr : x.2.1.val < 4*m+6 := ZMod.val_lt _
  rw [ZMod.val_natCast_of_lt (by omega),ZMod.val_natCast_of_lt (by omega)] at hv
  omega

end Mirror

end Kondo
