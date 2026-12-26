module

public import Kondo.TurnWall

@[expose] public section

noncomputable section

open Classical Matrix Finset

namespace Kondo

namespace Mirror

/-- Row, column coordinates with an even number of rows. -/
abbrev Panel (m n : ℕ) := Bool × Period m × ZMod (n+3)

variable {m n : ℕ} {t b : Period m} {x y : Panel m n} {u : ℝ}

def slope (r : Period m) : ZMod (n+3) := if r.val % 2 = 0 then 1 else -1

def vertical (x : Panel m n) := x.2.1 + (if x.1 then -1 else 1)

def visit (x : Panel m n) (a : Axis) : Panel m n :=
  (!x.1, if a = 0 then vertical x else x.2.1,
    if a = 2 then x.2.2 + (if x.1 then -slope x.2.1 else slope x.2.1) else x.2.2)

def topRow (x : Panel m n) := if x.1 then x.2.1 else x.2.1 + 1

def bar (b r : Period m) : ℝ := if r = b then -1 else 1

def link (b : Period m) (u : ℝ) (x : Panel m n) (a : Axis) :=
  if a = 0 then u * bar b (topRow x) else 1

def netJ (b : Period m) (u : ℝ) : Panel m n → Panel m n → ℝ := bonds visit (link b u)

def tint (x : Panel m n) : ℝ := if x.1 then -1 else 1

theorem visit_twice (x : Panel m n) (a : Axis) : visit (visit x a) a = x := by
  rcases x with ⟨s,r,q⟩
  cases s <;> fin_cases a <;> simp [visit,vertical]

theorem visit_inj (x : Panel m n) : Function.Injective (visit x) := by
  rcases x with ⟨s,r,q⟩
  let _ : Fact (1 < n+3) := ⟨by omega⟩
  let _ : Fact (1 < 4*m+6) := ⟨by omega⟩
  have h : (slope r : ZMod (n+3)) ≠ 0 := by unfold slope; split <;> simp
  intro a a' he
  cases s <;> fin_cases a <;> fin_cases a' <;>
    simp [visit,vertical,h] at he ⊢

theorem net_sym (b : Period m) (u : ℝ) (x y : Panel m n) :
    netJ b u x y = netJ b u y x := by
  refine bonds_symm visit (link b u) (Equiv.refl _) (fun i j a => ?_) (fun i a => ?_) x y
  · exact ⟨fun he => he ▸ visit_twice i a,fun he => he ▸ visit_twice j a⟩
  by_cases ha : a = 0
  · rcases i with ⟨s,r,q⟩
    cases s <;> simp [ha,link,topRow,visit,vertical]
  simp [link,ha]

theorem net_bip (b : Period m) (u : ℝ) : bipartite (@netJ m n b u) tint := by
  constructor
  · intro i
    unfold tint
    split <;> norm_num
  intro x y h
  obtain ⟨a,rfl⟩ := bonds_cover visit (link b u) _ _ h
  cases hx : x.1 <;> simp [visit,tint,hx]

end Mirror

end Kondo
