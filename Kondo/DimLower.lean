module

public import Kondo.DimKernel

@[expose] public section

noncomputable section

open Classical Matrix Finset
open scoped Matrix

namespace Kondo

namespace Dimer

open Mirror

variable {V : Type} [Fintype V] {K : V → V → ℝ} {η : V → ℝ} {σ : V → V}
  {a b s w : ℝ} {ω : Op V →ₗ[ℝ] ℝ}

theorem optimize (hl : 0 ≤ w) (hu : w ≤ 1/2) {A M : ℝ} (hm : w*A ≤ M) :
    (1+w^2/(1-w))/8 * A ≤
      (1-(w/(1-w))^2)/8 * A + (2*(w/(1-w))+(w/(1-w))^2)/8 * M := by
  have hp : 0 < 1-w := by linarith
  calc
    _ = (1-(w/(1-w))^2)/8 * A + (2*(w/(1-w))+(w/(1-w))^2)/8 * (w*A) := by
      field_simp
      ring
    _ ≤ _ := by gcongr

end Dimer

theorem dimer_lower {V : Type} [Fintype V] (K : V → V → ℝ) (η : V → ℝ) (σ : V → V)
    (hs : ∀ i, η i * η i = 1) (hc : ∀ i, η (σ i) = -η i)
    (hi : Function.Involutive σ) (w : ℝ) (hl : 0 ≤ w) (hu : w ≤ 1/2)
    (hm : w*offMass K ≤ ∑ i, K (σ i) i) (ω : Op V →ₗ[ℝ] ℝ)
    (hw : State ω) (hr : Isotropic ω) :
    (1+w^2/(1-w))/12 * offMass K - (2/3)*(ω (rkky K η) - minEnergy (rkky K η)) ≤
      offMoment K η ω := by
  have hp : 0 < 1-w := by linarith
  have ht : w/(1-w) ≤ 1 := (div_le_iff₀ hp).mpr (by linarith)
  linarith only [Dimer.optimize hl hu hm,Dimer.identity hs hc hi (by positivity) ht K hw hr]

end Kondo
