module

public import Kondo.Envelop
public import Kondo.Existence

@[expose] public section

noncomputable section

open Classical Matrix Finset
open scoped Matrix

namespace Kondo

open Kondo.Flow

variable {V : Type} [Fintype V] {o : V → ℕ} {J K : V → V → ℝ} {η : V → ℝ}
  {A B : Op V} {g u a b : ℝ}

def stateBox (V : Type) [Fintype V] := entryBox V ∩ {w : Entries V | State (density w)}

theorem stateBox_compact (V : Type) [Fintype V] : IsCompact (stateBox V) := by
  apply isCompact_Icc.inter_right
  unfold State
  simp only [Set.ofPred_and,Set.ofPred_forall]
  exact IsClosed.inter (isClosed_eq (continuous_density _) continuous_const)
    (IsClosed.inter (isClosed_iInter fun A => isClosed_eq (continuous_density Aᵀ)
      (continuous_density A)) (isClosed_iInter fun A =>
        isClosed_le continuous_const (continuous_density (Aᵀ * A))))

theorem State.in_box {ω : Op V →ₗ[ℝ] ℝ} (h : State ω) : coords ω ∈ stateBox V :=
  ⟨h.coords_mem,by change State (density _); rwa [density_coords]⟩

theorem stateBox_nonempty (V : Type) [Fintype V] : (stateBox V).Nonempty :=
  ⟨_,(vac_half V).1.in_box⟩

/-- Unrestricted finite-volume ground energy (total over all sites). -/
def minEnergy (A : Op V) := sInf {x : ℝ | ∃ ω, State ω ∧ ω A = x}

theorem energy_eq (A : Op V) {ω : Op V →ₗ[ℝ] ℝ} (h : State ω)
    (h0 : ∀ σ, State σ → ω A ≤ σ A) : minEnergy A = ω A := by
  have hh : IsLeast {x : ℝ | ∃ σ, State σ ∧ σ A = x} (ω A) := by
    refine ⟨⟨ω,h,rfl⟩,?_⟩
    rintro _ ⟨σ,hs,rfl⟩
    exact h0 σ hs
  exact hh.csInf_eq

theorem minEnergy_exists (A : Op V) : ∃ ω, State ω ∧ minEnergy A = ω A := by
  obtain ⟨x,hx,hm⟩ := (stateBox_compact V).exists_isMinOn (stateBox_nonempty V)
    (continuous_density A).continuousOn
  refine ⟨density x,hx.2,energy_eq _ hx.2 ?_⟩
  intro σ hσ
  have ht : density x A ≤ density (coords σ) A := hm hσ.in_box
  rwa [density_coords] at ht

theorem minEnergy_le (A : Op V) {ω : Op V →ₗ[ℝ] ℝ} (h : State ω) : minEnergy A ≤ ω A := by
  obtain ⟨x,hx,hm⟩ := (stateBox_compact V).exists_isMinOn (stateBox_nonempty V)
    (continuous_density A).continuousOn
  have ht (σ : Op V →ₗ[ℝ] ℝ) (hσ : State σ) : density x A ≤ σ A := by
    have hh : density x A ≤ density (coords σ) A := hm hσ.in_box
    rwa [density_coords] at hh
  rw [energy_eq A hx.2 ht]
  exact ht _ h

theorem Levels.eq_min (L : Levels A) : minEnergy A = L.equilibrium 0 A :=
  energy_eq A (L.state 0) L.minimal

end Kondo
