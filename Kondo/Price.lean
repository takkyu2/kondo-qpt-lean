module

public import Kondo.DTen
public import Kondo.Ensemble

@[expose] public section

noncomputable section

open Classical Matrix Finset
open scoped Matrix ComplexConjugate ComplexOrder

namespace Kondo

variable {V : Type} [Fintype V] {o : V → ℕ} {J : V → V → ℝ} {g u : ℝ}
  {A : Op V} {s : ℝ}

@[simp] theorem torque_trans : torqueᵀ = -torque := by
  rw [torque_matrix]
  simp [transpose_sub]
  module

theorem torque_even : EvenLocal torque := by
  rw [torque_matrix,EvenLocal,parityQ,charge_square]
  simp +decide [mul_sub,sub_mul,add_mul,mul_add,E_mul]
  module

theorem torque_cut :
    let X := (1:Atom) - (4:ℝ) • (torqueᵀ * torque)
    Xᵀ * X = X := by
  rw [torque_matrix]
  simp +decide [transpose_sub,mul_sub,sub_mul,add_mul,mul_add,E_mul]
  module

theorem plus_Qsite : comm plus charge = 0 := by
  rw [comm,plus,raising]
  simp +decide [raiseS,charge,mul_sub,sub_mul,mul_add,add_mul,E_mul]
  abel

theorem State.local_energy {ω : Op V →ₗ[ℝ] ℝ} (h : State ω) (i : V) :
    -(3/4) ≤ ω (atSite i exchange) := by
  rw [exchange_split,lift_sub,lift_smul,lift_sub,lift_one,map_sub,map_smul,map_sub,h.1,
    smul_eq_mul]
  change -(3/4) ≤ 1/4 * (1-ω (Q i)) - ω (P i)
  linarith [h.mass i,h.q i,h.t i]

theorem State.torque_le {ω : Op V →ₗ[ℝ] ℝ} (h : State ω) (i : V) :
    ω (atSite i (torqueᵀ * torque)) ≤ (1/2:ℝ)^2 := by
  have ht := h.2.2 (atSite i ((1:Atom) - (4:ℝ) • (torqueᵀ * torque)))
  rw [lift_transpose,← lift_mul,torque_cut,lift_sub,lift_one,lift_smul,map_sub,
    h.1,map_smul,smul_eq_mul] at ht
  linarith

def Prices (ω : Op V →ₗ[ℝ] ℝ) (a b : ℝ) : Prop :=
  0 ≤ a ∧ 0 ≤ b ∧ (∀ i s, ω (atSite i (Kcost s)) ≤ a^2) ∧
    ∀ i, ω (atSite i (torqueᵀ * torque)) ≤ b^2

namespace Levels

variable (L : Levels A) (T : ℝ)

theorem z_charge_zero (ht : total V plus * A = A * total V plus) (i : V) :
    L.equilibrium T (atSite i (locZ * charge)) = 0 := by
  have he := L.central T ht (atSite i (raiseSᵀ * charge))
  rw [total_local,comm_right,plus_Qsite,z_plus,mul_zero,add_zero,smul_mul_assoc,
    lift_smul,map_smul,smul_eq_mul] at he
  linarith

theorem k_price (ht : total V plus * A = A * total V plus) (i : V) (s : Bool) :
    L.equilibrium T (atSite i (Kcost s)) =
      3/16 - L.equilibrium T (atSite i exchange) / 2 := by
  rw [Kcost,lift_add,lift_sub,lift_smul,lift_one,lift_smul,lift_smul,
    map_add,map_sub,map_smul,map_smul,map_smul,(L.state T).1,L.z_charge_zero _ ht]
  simp only [smul_eq_mul]
  ring

theorem crude (ht : total V plus * A = A * total V plus) :
    Prices (L.equilibrium T) (3/4) (1/2) := by
  refine ⟨by norm_num,by norm_num,fun i s => ?_,(L.state T).torque_le⟩
  rw [L.k_price _ ht]
  linarith [(L.state T).local_energy i]

theorem improved (ht : total V plus * A = A * total V plus)
    (hv : ∀ i, -(3/10000) ≤ L.equilibrium T (atSite i exchange))
    (hq : ∀ i, 1/2-2/10000 ≤ L.equilibrium T (Q i))
    (hz : ∀ i, -(1/10000) ≤ L.equilibrium T (atSite i (elZ * locZ))) :
    Prices (L.equilibrium T) (7/16) (251/1000) := by
  refine ⟨by norm_num,by norm_num,fun i s => ?_,fun i => ?_⟩
  · rw [L.k_price _ ht]
    linarith [hv i]
  rw [torque_gram,lift_smul,lift_sub,lift_sub,lift_smul,lift_one,map_smul,map_sub,
    map_sub,map_smul,(L.state T).1,smul_eq_mul,smul_eq_mul]
  have hh := hq i
  unfold Q at hh
  linarith [hz i]

end Levels

end Kondo
