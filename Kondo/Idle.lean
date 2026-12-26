module

public import Kondo.TurnWall

@[expose] public section

noncomputable section

open Classical Matrix Finset

namespace Kondo

namespace Mirror

variable {V W P U : Type} {l r : W → V} {σ : W → ℝ}
  {J K : V → V → ℝ} {η : V → ℝ} {ζ : U → ℝ}

def idle (J : V → V → ℝ) (x y : V ⊕ (Bool × P)) : ℝ :=
  Sum.elim (fun a => Sum.elim (J a) (fun _ => 0) y) (fun _ => 0) x

def addSide (l : W → V) (s : Bool) : W ⊕ P → V ⊕ (Bool × P) :=
  Sum.map l (fun p => (s,p))

def idleColor (η : V → ℝ) : V ⊕ (Bool × P) → ℝ :=
  Sum.elim η (fun x => if x.1 then -1 else 1)

theorem idle_sides (h : Function.Bijective (Sum.elim l r)) :
    Function.Bijective (Sum.elim (addSide l false) (addSide r true) :
      ((W ⊕ P) ⊕ (W ⊕ P)) → _) := by
  have hv (a b : W) : l a ≠ r b := by
    intro hab
    have he := @h.1 (.inl a) (.inr b) hab
    cases he
  have hl : Function.Injective l := fun _ _ he => Sum.inl.inj (@h.1 (.inl _) (.inl _) he)
  have hr : Function.Injective r := fun _ _ he => Sum.inr.inj (@h.1 (.inr _) (.inr _) he)
  constructor
  · rintro ((i|i)|(i|i)) ((j|j)|(j|j)) <;>
      simp [addSide,hl.eq_iff,hr.eq_iff,hv,Ne.symm (hv _ _)]
  rintro (v|⟨s,p⟩)
  · obtain ⟨w,hw⟩ := h.2 v
    cases w with
    | inl i => exact ⟨.inl (.inl i),congrArg Sum.inl hw⟩
    | inr i => exact ⟨.inr (.inl i),congrArg Sum.inl hw⟩
  cases s
  · exact ⟨.inl (.inr p),rfl⟩
  exact ⟨.inr (.inr p),rfl⟩

theorem Wall.pad (h : Wall J η l r σ) :
    Wall (idle (P := P) J) (idleColor η) (addSide l false) (addSide r true)
      (Sum.elim σ (fun _ => 1)) := by
  refine ⟨idle_sides h.sides,?_,?_,?_,?_,?_⟩
  · rintro (i|i) <;> simp [h.sign]
  · rintro (i|i) (j|j) <;> simp [idle,addSide,h.inside]
  · rintro (i|i) (j|j) hn <;> simp [idle,addSide] at hn ⊢
    exact h.match' i j hn
  · rintro (i|i) <;> simp [idle,addSide,idleColor,h.cut]
  rintro (i|i) <;> simp [addSide,idleColor,h.color]

end Mirror

end Kondo
