module

public import Kondo.GroundMixed
public import Kondo.EdgeField
public import Kondo.PathLaw

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

variable {V : Type} [Fintype V]

def Slab.mixed (o : V → ℕ) (J : V → V → ℝ) (η : V → ℝ) (A : Op V)
    (ω : Op V →ₗ[ℝ] ℝ) (a : ℝ) : Prop :=
  ∀ (f : V → ℝ) (B : Op V),
    let Y := ∑ i, (η i * ∑ j, J i j ^ 2 * (f i - f j)) • Slab.slab A o a i
    let E := ω (Bᵀ * comm A B)
    0 ≤ E ∧ ω (Y*B)^2 ≤ (1/(((2:ℕ):ℝ)*a)+((48:ℕ):ℝ)*a) *
      ((∑ i, ∑ j, (J i j*(f i-f j))^2)/((2:ℕ):ℝ)) * E

namespace Pulse

open Mirror

variable {o : V → ℕ} {J : V → V → ℝ}
  {A X Y : Op V} {g u a t r : ℝ}

theorem ground_edges {L : V → V → ℝ} {η : V → ℝ} {ω : Op V →ₗ[ℝ] ℝ}
    (ho : Function.Injective o) (hj : ∀ i j, J i j = J j i) (hd : ∀ i, J i i = 0)
    (hu : 0 ≤ u) (hg : 0 < g) (hb : 3*g/4+u/2 ≤ 1)
    (hw : ∀ i j, J i j ≠ 0 → 1 ≤ |J i j|) (hz : ∀ i, ∑ j, |J i j| ≤ 6)
    (ha : 0 < a) (hl : a ≤ 1/512) (law : FiniteLaw (H o J g u) η)
    (hω : Ground (H o J g u) ω)
    (he : ∀ i, η i*η i = 1) (hL : ∀ i, ∑ j, L i j ^ 2 ≤ 6)
    (hz' : ∀ (n : ℕ), n ≠ 0 → ∀ f : V → ℝ,
      let Z := slabTrace o J g u a n
      (Z (twist L η f))^2 ≤ Real.exp ((n:ℝ)/a^2 * edges L f / 2) * (Z 0)^2)
    : Slab.mixed o L η (H o J g u) ω a := by
  simp only [Slab.mixed,Nat.cast_ofNat]
  intro f B
  have hA := H_trans o J g u hj
  have hc := slab_defect o J g u a ho hj hd hu hg.le hb hw hz ha hl (twist L η f)
  have hs := ground_susceptibility hA ha law hω (twist L η f) hc
    (field_scale o hA ha (L := L) (η := η) hz' f) B
  exact ⟨hs.1,hs.2.trans (ir_price ha (twist_cost he hL f) hs.1)⟩

end Pulse

/-- The zero-temperature mixed infrared estimate in the interacting half-filled cube.
The test matrix can be arbitrary and the edge cost counts each unoriented bond once. -/
theorem cube_mixed (m : ℕ) (g u a : ℝ) (hg : 0 < g) (hu : 0 ≤ u) (hb : 3*g/4+u/2 ≤ 1)
    (ha : 0 < a) (hl : a ≤ 1/512) (ω : Op (Cube m) →ₗ[ℝ] ℝ)
    (hω : Ground (H (ordering _) (cubeJ m) g u) ω) :
    Slab.mixed (ordering _) (cubeJ m) cubeColor (H (ordering _) (cubeJ m) g u) ω a := by
  exact Pulse.ground_edges (ordering_injective (Cube m)) cube_symm cube_zero hu hg hb
    (fun _ _ h => (Pulse.cube_unit _ _ h).ge) (fun i => (cube_abs i).le) ha hl
    (cube_finite m g u hg hu) hω (cube_bip m).1 Pulse.cube_rows
    (fun _ hn => Pulse.cube_trace (ordering_injective _) g u ha hn)

end Kondo
