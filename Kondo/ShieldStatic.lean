module

public import Kondo.ShieldMirror

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

variable {V : Type} [Fintype V]

def Slab.fields (o : V → ℕ) (J : V → V → ℝ) (η : V → ℝ) (g u a ε : ℝ) : Prop :=
  ∀ f : V → ℝ, (∀ i, |f i| ≤ 1/((600:ℕ):ℝ)) →
    ∀ ω : Op V →ₗ[ℝ] ℝ, State ω →
    let A := H o J g u
    let Y := ∑ i, (η i * ∑ j, J i j ^ 2 * (f i - f j)) • Slab.slab A o a i
    ω Y ≤ (1/(((4:ℕ):ℝ)*a^2)+((48:ℕ):ℝ)) * (∑ i, ∑ j, (J i j*(f i-f j))^2) +
      a*(ω A - minEnergy A) + ε * Fintype.card V

namespace Growth

open Kondo.Flow Pulse

variable {o : V → ℕ} {J K : V → V → ℝ}
  {i j : V} {g u a : ℝ} {n : ℕ} {S R : Finset V} {X : Op V}

open Mirror
variable {η f b c : V → ℝ} {t ε : ℝ}

theorem static_fields (m : Mild o J g u a) (hp : bipartite J η) (hs : sparse J)
    (h : ∀ f, calm f → a * minEnergy (H o J g u) ≤ price o J η g u a f + ε*Fintype.card V) :
    Slab.fields o J η g u a ε := by
  simp only [Slab.fields,Nat.cast_ofNat]
  intro f hf ω hω
  have hc : calm f := hf
  have he := press_static m (hc.twisted hp hs) hω
  have hh := h f hc
  unfold price at hh
  change ω (plane (H o J g u) o a (twist J η f)) ≤
    (1/(4*a^2)+48) * edges J f + a*(ω (H o J g u) - minEnergy (H o J g u)) +
    ε * Fintype.card V
  linear_combination he + hh + 16 * twist_sq hp hs f

end Growth

end Kondo
