module

public import Kondo.ReefAmp
public import Kondo.ReefAngle
public import Kondo.ReefEnds

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Reef

open Real DOS Bloch
open scoped ComplexConjugate

variable {N n m p q : ℕ} [NeZero N] {a b c d u v x y z : ℂ}


theorem cap (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) :
    ‖amplitude x y‖ ≤ margin (‖base x y‖^2) (triple x y) := by
  let r := ‖base x y‖/3
  have h0 : 0 ≤ r := by unfold r; positivity
  have h1 : r ≤ 1 := by
    unfold r base
    linarith only [norm_add_le (1+x) y,norm_add_le (1:ℂ) x,norm_one (α := ℂ),hx,hy]
  have hs : ‖base x y‖^2 = 9*r^2 := by unfold r; ring
  obtain ⟨hl,hh⟩ := bounds hx hy
  change triple x y ≤ upper r at hh
  rw [hs] at hl ⊢
  have hp : 0 ≤ margin (9*r^2) (triple x y) := by
    have hm := margin_up h0 h1
    unfold margin at hm ⊢
    linarith only [hm,hh]
  have ht := chord (by positivity) hl hh (slack_down h0 h1) (slack_up h0 h1)
  unfold slack at ht
  have he := amplitude_sq hx hy
  rw [hs] at he
  nlinarith only [hp,he,ht,sq_nonneg (‖amplitude x y‖-margin (9*r^2) (triple x y))]

end Reef

end Kondo
