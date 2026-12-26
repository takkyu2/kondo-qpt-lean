module

public import Kondo.ProbeCost

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace FilterSpin

open Thermo MeasureTheory

variable {V : Type} [Fintype V] {I : Type} [Fintype I]
  {A B X Y : Op V} {ω : Op V →ₗ[ℝ] ℝ} {a : Config V → ℝ}
  {q : Config V → ℝ → ℝ} {c d r s t T : ℝ}

open Readout

theorem single (hA : Aᵀ = A) (ht : 0 < T) (a : Config V → ℝ)
    (hq : ∀ i, ∃ b d, ∀ t, q i t = b+d*t+c*t^2)
    (hp : ∀ t, r ≤ free (A + diagonal (fun i => q i t)) T) :
    r ≤ free (outcome A a q c T) T := by
  let B := outcome A a q c T
  have hb : Bᵀ = B := outcome_trans hA _ _ _ _
  let ω := gibbs B T false
  have hm := expect_mass a ω
  have hh := Expected.le (((hm.sub basic).mul T).add (hm.mul r))
    (((hm.mul (free B T)).sub (expect_mul a ω B)).add (expect_cost A a hq T ω))
    (fun t => point hb (by rw [transpose_add,hA,diagonal_transpose]) ht (hp t) a t)
  rw [show ω 1 = 1 from (grand_state hb ht).1] at hh
  change r ≤ free B T
  change (1-1)*T+1*r ≤ 1*free B T - ω B + ω B at hh
  linarith only [hh]

end FilterSpin

end Kondo
