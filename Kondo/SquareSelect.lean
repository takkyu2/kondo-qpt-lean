module

public import Kondo.DemandDrift
public import Kondo.GibbsQ
public import Kondo.DemandDiag

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Fluctuation

open Kondo.Flow

open Thermo Readout OrderingField

variable {V : Type} [Fintype V] {o : V → ℕ} {J : V → V → ℝ} {η : V → ℝ}
  {ω : Op V →ₗ[ℝ] ℝ} {A B : Op V} {g u T h s δ : ℝ} {m : ℕ}

theorem select_le (hw : State ω) (c : Bool) {f : Config V → ℝ} (hf : ∀ i, 0 ≤ f i) :
    ω (selectQ V c*diagonal f*selectQ V c) ≤ ω (diagonal f) := by
  cases c
  · simp [selectQ]
  simp only [selectQ,↓reduceIte,chargeZero,diagonal_mul_diagonal]
  apply diag_le hw
  intro x
  split <;> simp [hf]

theorem sector (law : FiniteLaw A η) (ha : Aᵀ = A) (c : Bool)
    (hr : partitionQ A T false ≤ ((Fintype.card V:ℝ)+1)*partitionQ A T true)
    {f : Config V → ℝ} (hf : ∀ i, 0 ≤ f i)
    (he : gibbs A T false (diagonal f) ≤ 1) :
    gibbs A T c (diagonal f) ≤ (Fintype.card V:ℝ)+1 := by
  cases c
  · exact he.trans (by simp)
  obtain ⟨L⟩ := Levels.exists_of_symm ha
  have hz := (Real.exp_pos _).trans_le (L.part_min law T true)
  have hz' := (Real.exp_pos _).trans_le (L.part_min law T false)
  have hv := (select_le (L.gibbs_state law T false) true hf).trans he
  change trace (heat A T * (selectQ V false * _ * selectQ V false))/partitionQ A T false ≤ 1 at hv
  rw [show selectQ V false = 1 by simp [selectQ],one_mul,mul_one,div_le_iff₀ hz',one_mul] at hv
  exact (div_le_iff₀ hz).mpr (hv.trans hr)

end Fluctuation

end Kondo
