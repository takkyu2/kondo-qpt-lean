module

public import Kondo.Parabola

@[expose] public section

noncomputable section

open Classical Matrix Finset
open scoped Matrix

namespace Kondo

open Kondo.Flow

variable {V : Type} [Fintype V] {o : V → ℕ} {J K : V → V → ℝ} {η : V → ℝ}
  {A B : Op V} {g u a b : ℝ}

namespace Path

variable {D : Op V} {P : ℝ → ℝ} {r : ℝ}

theorem variation_bound (hab : a < b) (hc : Continuous P)
    (hv : ∀ t ∈ Set.Icc a b, ∃ ω, State ω ∧
      minEnergy (parabola A B D r t) = ω (parabola A B D r t) ∧
      ∃ v, HasDerivAt P v t ∧ |ω B - 2*t*ω D| ≤ v) :
    |minEnergy (parabola A B D r b) - minEnergy (parabola A B D r a)| ≤ P b - P a := by
  apply variation hab (achieved A B D r hab.le) hc
  intro t ht
  obtain ⟨ω,hω,h0,v,hv,he⟩ := hv t ht
  exact ⟨fun s => ω (parabola A B D r s),_,v,h0.symm,fun s => minEnergy_le _ hω,
    contact_test A B D r t ω,hv,he⟩

theorem compare (A B D : Op V) (g u : ℝ)
    (h1 : |minEnergy (parabola A B D (g^2) g) -
      minEnergy (parabola A B D (g^2) 0)| ≤ u)
    (h2 : |minEnergy (parabola A B D 0 g) - minEnergy (parabola A B D 0 0)| ≤ u)
    (ω : Op V →ₗ[ℝ] ℝ) (h : State ω) (q : ℝ)
    (hs : ω (A + g • B) ≤ minEnergy (A + g • B) + q) :
    g^2 * ω D ≤ minEnergy (A + g^2 • D) - minEnergy A + 2*u + q := by
  have ht := minEnergy_le (parabola A B D 0 g) h
  rw [parabola,parabola,sub_self,zero_smul,add_zero,zero_smul,add_zero] at h1
  rw [show g^2 - (0:ℝ)^2 = g^2 by ring] at h1
  rw [show parabola A B D 0 0 = A by simp [parabola]] at h2
  rw [formula] at ht
  rw [map_add,map_smul,smul_eq_mul] at hs
  linarith [abs_le.mp h1,abs_le.mp h2]

end Path

end Kondo
