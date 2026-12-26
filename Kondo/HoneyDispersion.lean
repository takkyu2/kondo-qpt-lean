module

public import Kondo.RadialLow

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

theorem honey_dispersion (L : ℕ) (d : ℝ) (hd : 0 < d) (ht : d ≤ 1/80000000)
    (hv : 1000000 ≤ ((L:ℝ)+3)*d) :
    let K := freeK (honeyJ L) d
    let A := (∑ i, ∑ j, K i j)/(Fintype.card (Honey L):ℝ)
    let D := offMass K/(Fintype.card (Honey L):ℝ)
    let T := (1/3:ℝ) • Matrix.of (honeyJ L)
    let joint := fun U e (τ : Honey L → ℝ) => Readout.Eigen K U e ∧ ∀ i, (T^2) *ᵥ U i = τ i • U i
    (∃ U e τ, joint U e τ) ∧ ∀ U e τ, joint U e τ → ∀ i,
      let z := Real.sqrt (1-τ i)
      let y := e i/D
      0 ≤ τ i ∧ τ i ≤ 1 ∧ 0.435*(1-Real.sqrt (τ i)) ≤ y ∧
      (1/20000 ≤ z → z ≤ 0.008 → 0.689*z ≤ y) ∧
      (1/20000 ≤ z → z ≤ 0.1 → 0.485*z ≤ y) ∧
      (1/20000 ≤ z → z ≤ 0.25 → 0.245*z ≤ y) ∧
      max 0 (1-y-y/(2*0.00225)) ≤ (1-e i/A)^2*τ i^54000+0.000135 := by
  have hb : (10000000:ℝ) ≤ (L:ℝ)+3 := by
    linarith only [hv,mul_le_mul_of_nonneg_left ht (by positivity : 0 ≤ (L:ℝ)+3)]
  have h : Reverse.Size L d := ⟨hd,ht,by exact_mod_cast hb,hv⟩
  refine ⟨Joint.honey_basis hd (Radial.parameters h).1,?_⟩
  intro U e τ he i
  obtain ⟨h1,h2,_,h3,_,h4,_,_,_,h5,_,_,h6⟩ := Radial.laws h (show Joint.Bands _ _ U e τ from he) i
  exact ⟨h1,h2,h3,h4,h5,h6,Radial.low_bound h he i⟩

end Kondo
