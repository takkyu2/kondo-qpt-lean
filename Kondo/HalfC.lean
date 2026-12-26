module

public import Kondo.RKKYComp
public import Kondo.Doping

@[expose] public section

noncomputable section

open Classical Matrix Finset
open MeasureTheory Filter Topology
open scoped Matrix ComplexConjugate ComplexOrder

namespace Kondo

variable {V : Type} [Fintype V] {A B : Op V} {η : V → ℝ} {T : ℝ}

/-- Orthogonal projection onto net electronic charge zero. -/
def chargeZero (V : Type) [Fintype V] : Op V :=
  diagonal fun x => if net x = 0 then 1 else 0

/-- true selects the half-filled canonical trace, false the full trace at
the symmetric chemical potential. -/
def selectQ (V : Type) [Fintype V] (canonical : Bool) : Op V :=
  if canonical then chargeZero V else 1

theorem select_t (c : Bool) : (selectQ V c)ᵀ = selectQ V c := by
  cases c <;> simp [selectQ,chargeZero]

theorem select_sq (c : Bool) : selectQ V c * selectQ V c = selectQ V c := by
  cases c
  · simp [selectQ]
  simp only [selectQ,↓reduceIte,chargeZero,diagonal_mul_diagonal]
  congr 1
  funext i
  split <;> simp

theorem select_zero (V : Type) [Fintype V] : selectQ V true * totalQ V = 0 := by
  rw [selectQ,ite_eq_left rfl,chargeZero,charge_diagonal,diagonal_mul_diagonal]
  ext i j
  rw [diagonal_apply]
  split_ifs <;> simp_all

theorem select_comm (hc : totalQ V * A = A * totalQ V) (c : Bool) :
    selectQ V c * A = A * selectQ V c := by
  cases c
  · simp [selectQ]
  simp only [selectQ,↓reduceIte,chargeZero]
  ext i j
  rw [diagonal_mul,mul_diagonal]
  by_cases h : net i = net j
  · rw [h,mul_comm]
  rw [net_off hc i j h,mul_zero,zero_mul]

theorem half_select {ω : Op V →ₗ[ℝ] ℝ} (h : Half ω) (c : Bool) : ω (selectQ V c) = 1 := by
  cases c
  · simp [selectQ,h.1.1]
  have he : totalQ V * diagonal (fun x => (net x)⁻¹) = 1 - selectQ V true := by
    rw [charge_diagonal,diagonal_mul_diagonal,selectQ,ite_eq_left rfl,chargeZero]
    ext i j
    rw [Matrix.sub_apply,Matrix.one_apply,diagonal_apply,diagonal_apply]
    by_cases h1 : i = j
    · subst j
      by_cases h2 : net i = 0 <;> simp [h2]
    simp [h1]
  have h1 := (half_iff.mp h).2 (diagonal fun x => (net x)⁻¹)
  rw [he,map_sub,h.1.1,zero_mul] at h1
  exact (sub_eq_zero.mp h1).symm

end Kondo
