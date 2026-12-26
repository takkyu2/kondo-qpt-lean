module

public import Kondo.DimCalc
public import Kondo.WallLine
public import Kondo.NeelTest

@[expose] public section

noncomputable section

open Classical Matrix Finset
open scoped Matrix

namespace Kondo

namespace Dimer

open Mirror

variable {V : Type} [Fintype V] {K : V → V → ℝ} {η : V → ℝ} {σ : V → V}
  {a b s w : ℝ} {ω : Op V →ₗ[ℝ] ℝ}

omit [Fintype V] in
theorem moves (hs : ∀ i, η i * η i = 1) (hc : ∀ i, η (σ i) = -η i) (x : V) :
    σ x ≠ x := by
  intro he
  have ha := hc x
  rw [he] at ha
  nlinarith [hs x]

theorem dimer_state (hs : ∀ i, η i * η i = 1) (hc : ∀ i, η (σ i) = -η i)
    (hi : Function.Involutive σ) (hab : a^2+b^2 = 1) :
    ∃ ρ : Op V →ₗ[ℝ] ℝ, State ρ ∧ ∀ i j, i ≠ j →
      ρ (spinPair i j) = η i * η j *
        ((1-(2*a*b)^2)/4 + if σ i = j then a*b+(2*a*b)^2/4 else 0) := by
  let P (i : V) := η i = 1
  have hflip (x : V) : P (σ x) ↔ ¬P x := by
    have : η x = 1 ∨ η x = -1 := sq_eq_one_iff.mp (by rw [pow_two,hs])
    unfold P
    rw [hc]
    rcases this with h|h <;> norm_num [h]
  let W := Subtype P
  let l : W → V := Subtype.val
  let r := σ ∘ l
  have h : Function.Bijective (Sum.elim l r) := paired_of_flip σ P hi hflip
  have hη (u : Bool) (i : W) : η (site l r u i) = side u := by
    have hh : η (l i) = 1 := i.property
    cases u <;> simp [site,side,show r i = σ (l i) from rfl,hc,hh]
  have hr (u : Bool) (i : W) : σ (site l r u i) = site l r (!u) i := by
    cases u
    · rfl
    exact hi _
  have he (u v : Bool) (i j : W) : site l r u i = site l r v j ↔ u = v ∧ i = j := by
    have hh := h.1.eq_iff (a := if u then .inr i else .inl i) (b := if v then .inr j else .inl j)
    cases u <;> cases v <;> simpa [site] using hh
  have ho (x : V) : ∃ u i, site l r u i = x := by
    obtain ⟨i,rfl⟩ := h.2 x
    cases i with
    | inl i => exact ⟨false,i,rfl⟩
    | inr i => exact ⟨true,i,rfl⟩
  refine ⟨_,trial h (norm_piece hab),?_⟩
  intro x y hn
  obtain ⟨u,i,rfl⟩ := ho x
  obtain ⟨v,j,rfl⟩ := ho y
  rw [hη,hη,hr]
  by_cases hij : i = j
  · subst j
    have huv : u ≠ v := fun h => hn (by rw [h])
    have hv : (!u) = v := by cases u <;> cases v <;> simp at huv ⊢
    rw [partners h hab u v huv,hv,ite_eq_left rfl]
    ring
  rw [unrelated h hab u v hij]
  simp [he,hij]

end Dimer

end Kondo
