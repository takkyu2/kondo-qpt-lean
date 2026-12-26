module

public import Kondo.DemandDiag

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

def energyQ (A : Op V) (T : ℝ) (c : Bool) := -T*Real.log (partitionQ A T c)

theorem trace_le (ha : Aᵀ = A) (ht : 0 < T) :
    partitionQ A T true ≤ partitionQ A T false := by
  let ω := gibbs A T false
  have hw : State ω := FilterSpin.grand_state ha ht
  have ho : ω (selectQ V true) ≤ 1 := by
    simp only [selectQ,↓reduceIte,chargeZero]
    refine (diag_le hw (t := fun _ => 1) ?_).trans_eq (diag_const hw _)
    intro x
    split <;> norm_num
  have hz : 0 < partitionQ A T false := by rw [← Warm.partition]; exact positive ha T
  rw [partitionQ, Warm.mean hz]
  exact mul_le_of_le_one_right hz.le ho

theorem freeQ (ha : Aᵀ = A) (ht : 0 < T) (c : Bool)
    (hr : partitionQ A T false ≤ (Fintype.card V + 1 : ℝ) * partitionQ A T true) :
    free A T ≤ energyQ A T c ∧
    energyQ A T c ≤ free A T + T*Real.log (Fintype.card V + 1 : ℝ) := by
  have hp : 0 < partitionQ A T false := by rw [← Warm.partition]; exact positive ha T
  have hh := trace_le ha ht
  have hv : 0 < partitionQ A T true := pos_of_mul_pos_right (hp.trans_le hr) (by positivity)
  rw [energyQ,free,Warm.partition]
  cases c
  · refine ⟨le_rfl,le_add_of_nonneg_right ?_⟩
    exact mul_nonneg ht.le (Real.log_nonneg (by simp))
  have he := Real.log_le_log hp hr
  rw [Real.log_mul (by positivity) hv.ne'] at he
  constructor
  · exact mul_le_mul_of_nonpos_left (Real.log_le_log hv hh) (by linarith only [ht])
  linarith only [mul_le_mul_of_nonneg_left he ht.le]

end OrderingField

end Kondo
