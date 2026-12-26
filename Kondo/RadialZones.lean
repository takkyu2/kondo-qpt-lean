module

public import Kondo.RadialRate
public import Kondo.RadialDigits

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Radial

open Real DOS Reverse Bloch
open scoped ComplexConjugate

variable {N n m p q : ℕ} [NeZero N] {a b c d u v x y z : ℂ}


open Diffusion Trinomial
variable {L : ℕ} {D A d : ℝ} {U : Honey L → Honey L → ℝ} {e τ : Honey L → ℝ}

def Zone (x y : ℝ) : Prop :=
  (1/20000 ≤ x → x ≤ 0.008 → 0.689*x ≤ y) ∧
  (1/20000 ≤ x → x ≤ 0.015 → 0.67*x ≤ y) ∧
  (1/20000 ≤ x → x ≤ 0.03 → 0.633*x ≤ y) ∧
  (1/20000 ≤ x → x ≤ 0.06 → 0.565*x ≤ y) ∧
  (1/20000 ≤ x → x ≤ 0.1 → 0.485*x ≤ y) ∧
  (1/20000 ≤ x → x ≤ 0.15 → 0.395*x ≤ y) ∧
  (1/20000 ≤ x → x ≤ 0.2 → 0.316*x ≤ y) ∧
  (1/20000 ≤ x → x ≤ 0.25 → 0.245*x ≤ y)

theorem zones (hd : 0 < d) (hd' : d ≤ 1/80000000) (hv : 400000000000 < L+3)
    (hD : 0 < D) (hD' : D ≤ 0.1342) (hr : Regular (freeK (honeyJ L) d) A)
    (he : Joint.Bands (freeK (honeyJ L) d) (walk L) U e τ)
    (i : Honey L) : 0 ≤ τ i ∧ τ i ≤ 1 ∧ Zone (√(1-τ i)) (e i/D) := by
  obtain ⟨j,a,ha,hj,_⟩ := Bloch.select hr (free_invariant L hd) he i
  have ht : τ i ≤ 1 := by
    have hw := (band_bounds j).2
    unfold band at hw
    linarith
  have hy := (sq_sqrt (sub_nonneg.mpr ht)).symm
  refine ⟨by linarith only [hj,sq_nonneg ‖honeyF j‖],ht,?_⟩
  exact ⟨fun hx hl => fit8.eigen hx hl hd hd' hv hD hD' hr he i hy,
    fun hx hl => fit15.eigen hx hl hd hd' hv hD hD' hr he i hy,
    fun hx hl => fit30.eigen hx hl hd hd' hv hD hD' hr he i hy,
    fun hx hl => fit60.eigen hx hl hd hd' hv hD hD' hr he i hy,
    fun hx hl => fit100.eigen hx hl hd hd' hv hD hD' hr he i hy,
    fun hx hl => fit150.eigen hx hl hd hd' hv hD hD' hr he i hy,
    fun hx hl => fit200.eigen hx hl hd hd' hv hD hD' hr he i hy,
    fun hx hl => fit250.eigen hx hl hd hd' hv hD hD' hr he i hy⟩

end Radial

end Kondo
