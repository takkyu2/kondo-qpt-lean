module

public import Kondo.DimState

@[expose] public section

noncomputable section

open Classical Matrix Finset
open scoped Matrix

namespace Kondo

namespace Dimer

open Mirror

variable {V W : Type} [Fintype V] [Fintype W] {l r : W → V} {a b : ℝ}
  (h : Function.Bijective (Sum.elim l r))

theorem unrelated (hc : a^2+b^2 = 1) (s t : Bool) {i j : W} (hne : i ≠ j) :
    expect (vector h (piece a b)) (spinPair (site l r s i) (site l r t j)) =
      side s * side t * ((1-(2*a*b)^2)/4) := by
  obtain ⟨h1,h2,h3⟩ := mean_piece a b s
  obtain ⟨h4,h5,h6⟩ := mean_piece a b t
  rw [vector_pair h (norm_piece hc)]
  simp only [bondValue,pair_split (norm_piece hc) hne,h1,h2,h3,h4,h5,h6]
  congr 1
  linear_combination (a^2+b^2+1)/4*hc

theorem related (hc : a^2+b^2 = 1) (i : W) :
    expect (vector h (piece a b)) (spinPair (l i) (r i)) = -(1/4+a*b) := by
  obtain ⟨h1,h2,h3⟩ := paired_piece hc
  have hp := vector_pair h (norm_piece hc) false true i i
  simp only [bondValue,pair_cell (norm_piece hc),arm,side,site,Bool.false_eq_true,
    ↓reduceIte,h1,h2,h3] at hp
  rw [hp]
  ring

theorem exchange_sites {i j : V} (hne : i ≠ j) : spinPair i j = spinPair j i := by
  rw [spinPair,spinPair,disjoint_sites hne locZ,disjoint_sites hne raiseS,
    disjoint_sites hne raiseSᵀ,add_comm (atSite j raiseSᵀ * _)]

theorem partners (hc : a^2+b^2 = 1) (s t : Bool) (hne : s ≠ t) (i : W) :
    expect (vector h (piece a b)) (spinPair (site l r s i) (site l r t i)) =
      side s * side t * (1/4+a*b) := by
  have he : r i ≠ l i := by
    intro he
    cases @h.1 (.inr i) (.inl i) he
  cases s <;> cases t <;> simp [site,side,exchange_sites he,related h hc] at hne ⊢

end Dimer

end Kondo
