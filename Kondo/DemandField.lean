module

public import Kondo.DemandMeasure
public import Kondo.DemandDrift
public import Kondo.DemandTrace

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace OrderingField

open Thermo Readout

variable {V : Type} [Fintype V] {o : V → ℕ} {J : V → V → ℝ} {η : V → ℝ}
  {A X : Op V} {ω : Op V →ₗ[ℝ] ℝ} {g u T h s r : ℝ} {m : ℕ}

theorem side (ho : Function.Injective o) (hj : ∀ i j, J i j = J j i)
    (hp : bipartite J η) (hg : 0 ≤ g) (hu : 0 ≤ u) (ht : 0 < T) (h : ℝ) (c : Bool) :
    let B := H o J g u - h • M η
    free B T ≤ energyQ B T c ∧
      energyQ B T c ≤ free B T + T*Real.log (Fintype.card V + 1 : ℝ) := by
  have hb : (H o J g u - h • M η)ᵀ = H o J g u - h • M η := by
    rw [transpose_sub,transpose_smul,trans,H_trans _ _ _ _ hj]
  exact freeQ hb ht c (insert_ratio ho hj hp hg hu ht η h)

theorem compare [Nonempty V] (ho : Function.Injective o) (hj : ∀ i j, J i j = J j i)
    (hp : bipartite J η) (hg : 0 ≤ g) (hu : 0 ≤ u) (ht : 0 < T) (hh : 0 ≤ h) (c : Bool) :
    let A := H o J g u
    let n := (Fintype.card V:ℝ)
    let ω := gibbs A T false
    h * (n⁻¹ * ω (M η * M η)) ≤
      3*(energyQ A T c - energyQ (A-h • M η) T c) +
      3*T*Real.log (n+1) + 5*T + g := by
  have hv := (side ho hj hp hg hu ht 0 c).1
  rw [zero_smul,sub_zero] at hv
  have hb := (side ho hj hp hg hu ht h c).2
  have he := (finite o hj hp.1 hg u ht hh).2
  dsimp only at *
  linarith only [he,hv,hb]

end OrderingField

end Kondo
