module

public import Kondo.WaveTotal

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Infra

open Readout Real

variable {V : Type} [Fintype V] {K U : V → V → ℝ} {η e : V → ℝ}
  {ω : Op V →ₗ[ℝ] ℝ} {D N C δ q d m r x y z : ℝ}

def count (K : V → V → ℝ) := offMass K/(Fintype.card V)
def moment (K : V → V → ℝ) (η : V → ℝ) (ω : Op V →ₗ[ℝ] ℝ) :=
  offMoment K η ω / Fintype.card V / count K

def charge (e : V → ℝ) (D q : ℝ) := (∑ i, bill q (e i/D))/Fintype.card V

def bottom (U : V → V → ℝ) (e η : V → ℝ) (ω : Op V →ₗ[ℝ] ℝ) (D q : ℝ) :=
  (∑ i, low q (e i/D)*Readout.mass η ω (U i))/Fintype.card V

theorem account [Nonempty V] (h : Modal K η ω (Fintype.card V*δ)) (he : Eigen K U e)
    (hp : 0 < count K) (hc : 0 ≤ moment K η ω) (hq : 0 < q) :
    moment K η ω - √(moment K η ω)*charge e (count K) q - δ/(q*count K) ≤
      bottom U e η ω (count K) q :=
  normalized h he rfl rfl (mul_div_cancel₀ _ hp.ne').symm (by positivity) hp hc hq

end Infra

end Kondo
