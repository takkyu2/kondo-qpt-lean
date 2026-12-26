module

public import Kondo.ArrowSmall

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

variable {V : Type} [Fintype V]

def Slab.edgesBound (o : V → ℕ) (J : V → V → ℝ) (η : V → ℝ) (g u a ε : ℝ) : Prop :=
  ∀ f : V × V → ℝ, (∀ i j, f (i,j) = -f (j,i)) → (∀ i, |f i| ≤ 1/((300:ℕ):ℝ)) →
    ∀ ω : Op V →ₗ[ℝ] ℝ, State ω →
    let A := H o J g u
    let Y := ∑ i, (η i * ∑ j, J i j ^ 2 * f (i,j)) • Slab.slab A o a i
    ω Y ≤ (1/(((4:ℕ):ℝ)*a^2)+((48:ℕ):ℝ)) * (∑ i, ∑ j, (J i j*f (i,j))^2) +
      a*(ω A - minEnergy A) + ε * Fintype.card V

namespace Arrows

open Pulse Mirror Growth

variable {W : Type} [Fintype W] {l r : W → V}
  {o : V → ℕ} {J K : V → V → ℝ} {η : V → ℝ} {σ : W → ℝ}
  {g u a t ε : ℝ} {f b c : V × V → ℝ}

theorem static (m : Mild o J g u a) (hp : bipartite J η) (hs : sparse J)
    (h : ∀ f, Skew f → Small f → a * minEnergy (H o J g u) ≤ debit o J η g u a f +
      ε*Fintype.card V) : Slab.edgesBound o J η g u a ε := by
  simp only [Slab.edgesBound,Nat.cast_ofNat]
  intro f hsf hf ω hω
  have hc : Small f := hf
  have he := press_static m (hc.faint hp hs) hω
  have hh := h f hsf hc
  unfold debit at hh
  change ω (plane (H o J g u) o a (source J η f)) ≤
    (1/(4*a^2)+48) * cost J f + a*(ω (H o J g u) - minEnergy (H o J g u)) +
    ε * Fintype.card V
  linear_combination he + hh + 16 * source_sq hp hs f

end Arrows

end Kondo
