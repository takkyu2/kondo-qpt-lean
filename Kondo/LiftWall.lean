module

public import Kondo.Idle

@[expose] public section

noncomputable section

open Classical Matrix Finset

namespace Kondo

namespace Mirror

variable {V W P U : Type} {l r : W → V} {σ : W → ℝ}
  {J K : V → V → ℝ} {η : V → ℝ} {ζ : U → ℝ}

def extendK (e : V ⊕ (Bool × P) ≃ U) (J : V → V → ℝ) (i j : U) :=
  idle J (e.symm i) (e.symm j)

theorem Wall.rename (h : Wall J η l r σ) (e : V ≃ U)
    (he : ∀ x, ζ (e x) = η x) :
    Wall (fun i j => J (e.symm i) (e.symm j)) ζ (e ∘ l) (e ∘ r) σ := by
  have hh : Sum.elim (e ∘ l) (e ∘ r) = e ∘ Sum.elim l r := by
    funext x
    cases x <;> rfl
  refine ⟨hh ▸ e.bijective.comp h.sides,h.sign,?_,?_,?_,?_⟩
  · intro i j; simp [h.inside]
  · intro i j hn; simp [h.match' _ _ hn]
  · intro i; simp [he,h.cut]
  intro i; simp [he,h.color]

variable (e : V ⊕ (Bool × P) ≃ U)

theorem Tracks.extend {i j : V} (h : Tracks J K η i j)
    (he : ∀ x, ζ (e x) = idleColor η x) :
    Tracks (extendK e J) (extendK e K) ζ (e (.inl i)) (e (.inl j)) := by
  obtain ⟨h0,W,l,r,σ,hw,hv,k,rfl,rfl⟩ := h
  exact ⟨by simp [extendK,idle,h0],_,_,_,_,hw.pad.rename e he,hv.pad.rename e he,.inl k,rfl,rfl⟩

theorem extend_sym (h : ∀ i j, J i j = J j i) (x y : U) :
    extendK e J x y = extendK e J y x := by
  unfold extendK
  cases e.symm x <;> cases e.symm y <;> simp [idle,h]

theorem extend_bip (h : bipartite J η) (he : ∀ x, ζ (e x) = idleColor η x) :
    bipartite (extendK e J) ζ := by
  constructor
  · intro x
    obtain ⟨i,rfl⟩ := e.surjective x
    rw [he]
    rcases i with i|⟨s,p⟩
    · exact h.1 i
    cases s <;> simp [idleColor]
  intro x y hj
  obtain ⟨i,rfl⟩ := e.surjective x
  obtain ⟨j,rfl⟩ := e.surjective y
  rw [he,he]
  cases i <;> cases j <;> simp [extendK,idle] at hj
  exact h.2 _ _ hj

end Mirror

end Kondo
