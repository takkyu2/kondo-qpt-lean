module

public import Kondo.GroundMax
public import Kondo.GroundOpt
public import Kondo.GroundDress
public import Kondo.QuadSlab

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Pulse



variable {V : Type} [Fintype V] {A X Y B N D : Op V} {e a d c : ℝ}
    {i : Config V} {ω : Op V →ₗ[ℝ] ℝ}

variable {o : V → ℕ} {η : V → ℝ}

theorem ground_susceptibility (hA : Aᵀ = A) (ha : 0 < a) (law : FiniteLaw A η)
    (hw : Ground A ω) (f : V → ℝ)
    (hd : Cap (curvature o A a f - (1/2:ℝ) • (plane A o a f)^2) d)
    (he : ∀ (s : ℝ) (ρ : Op V →ₗ[ℝ] ℝ), State ρ →
      |ρ (slabStep o A a (s • f))| ≤ Real.exp (c*s^2-a*minEnergy A)) (M : Op V) :
    0 ≤ ω (Mᵀ * comm A M) ∧
    ω (plane A o a f * M)^2 ≤ (c+d) * (a * ω (Mᵀ * comm A M)) := by
  obtain ⟨L⟩ := Levels.exists_of_symm hA
  obtain ⟨i,hi,hω⟩ := bottom_column L law hw
  rw [show ω = column L i from LinearMap.ext hω]
  refine ⟨energy_nn L hi M,linear_opt L hi ha M ?_⟩
  intro R
  have hh := plane_symm o hA ha f
  apply (gap_response L hi ha hh R).trans
  exact probe_estimate L hi (slab_quad o hA ha f) hh hd
    (fun s => unweighted L hA i f _ s (he s)) _

end Pulse

end Kondo
