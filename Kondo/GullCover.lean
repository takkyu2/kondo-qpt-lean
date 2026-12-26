module

public import Kondo.GullTable1
public import Kondo.GullTable2
public import Kondo.GullTable3

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Gull

open Real

variable {h l n m k i j z : ℕ} {a b c d p r t w x y u v : ℝ}

theorem cover (ps : List (ℕ × ℕ)) (hv : chart h ps l) :
    ∀ y : ℝ, l ≤ y*S → y*S < h →
      ∃ i j z, cell i j z ∧ i ≤ y*S ∧ y*S ≤ j := by
  induction ps generalizing l with
  | nil =>
    change decide (l=h) = true at hv
    have := of_decide_eq_true hv
    subst l
    exact fun y hl hh => False.elim ((not_le.mpr hh) hl)
  | cons p ps ih =>
    change (decide (cell l p.1 p.2) && chart h ps p.1) = true at hv
    rw [Bool.and_eq_true,decide_eq_true_eq] at hv
    intro y hl hh
    rcases le_total (y*S) (p.1:ℝ) with h'|h'
    · exact ⟨_,_,_,hv.1,hl,h'⟩
    exact ih hv.2 y h' hh

theorem covered (hy : 0 ≤ y) (hu : y < 1/4) :
    ∃ i j z, cell i j z ∧ i ≤ y*S ∧ y*S ≤ j := by
  by_cases h : y*S < ((2798376:ℕ):ℝ)
  · exact cover _ strip1_ok y (by rw [Nat.cast_zero]; unfold S; positivity) h
  by_cases h' : y*S < ((7441162:ℕ):ℝ)
  · exact cover _ strip2_ok y (le_of_not_gt h) h'
  exact cover _ strip3_ok y (le_of_not_gt h') (by norm_num [S]; linarith)

end Gull

end Kondo
