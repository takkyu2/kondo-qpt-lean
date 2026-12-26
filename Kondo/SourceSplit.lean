module

public import Kondo.FactorBound

@[expose] public section

noncomputable section

open Classical Matrix Finset
open scoped Matrix ComplexConjugate ComplexOrder

namespace Kondo

variable {V : Type} [Fintype V] {o : V → ℕ} {J : V → V → ℝ} {g u : ℝ}
  {A : Op V} {s : ℝ}

open Resp

def hubForce (t : Bool) := localForce 0 1 t

theorem hubGram (t : Bool) : anti (hubForce t)ᵀ (hubForce t) = (1/4:ℝ) • 1 := by
  rw [hubForce,localForce,vertex,comm,charge_square,identity8]
  cases t <;> simp +decide [anti,lower,transpose_add,transpose_sub,mul_sub,sub_mul,
    mul_add,add_mul,E_mul] <;> module

theorem hubZ (o : V → ℕ) (t : Bool) (i j : V) :
    atSite j locZ * oddLine o (hubForce t) i = oddLine o (hubForce t) i * atSite j locZ := by
  apply comm_eq.mp
  change comm _ (force o 0 1 i t) = _
  rw [z_force]
  simp

theorem force_sum (o : V → ℕ) (g u : ℝ) (t : Bool) (i : V) :
    sources o g u t i = g • oddLine o (Kforce t) i + u • oddLine o (hubForce t) i := by
  have he : localForce g u t = g • Kforce t + u • hubForce t := by
    simp only [hubForce,localForce,vertex,comm,Kforce,mul_add,add_mul,
      smul_mul_assoc,mul_smul_comm]
    module
  rw [sources,force,he,lift_add,lift_smul,lift_smul,mul_add,mul_smul_comm,mul_smul_comm]
  rfl

theorem torque_site (o : V → ℕ) (J : V → V → ℝ) (g u : ℝ) (j : V) :
    comm (atSite j locZ) (H o J g u) = g • atSite j torque := by
  have he : comm (g • exchange + (u/2) • (charge * charge)) locZ = -(g • torque) := by
    have hz : locZ * (charge * charge) = charge * charge * locZ := by
      rw [← mul_assoc,z_charge,mul_assoc,z_charge,mul_assoc]
    rw [comm,torque,comm,add_mul,mul_add,smul_mul_assoc,smul_mul_assoc,
      mul_smul_comm,mul_smul_comm,hz]
    module
  rw [comm_swap,z_response,he,lift_neg,lift_smul,neg_neg]

def spinK (o : V → ℕ) (j : V) (t : Bool) (i : V) :=
  atSite j locZ * oddLine o (Kforce t) i + atSite j torque * c o i t

theorem spinK_at (o : V → ℕ) (j : V) (t : Bool) :
    spinK o j t j = oddLine o (Kspin t) j := by
  rw [spinK,oddLine,oddLine,c,Kspin,comm_left]
  simp only [Kforce,torque,mul_add,lift_add,lift_mul,← mul_assoc,← jw_here]

theorem spin_sum (o : V → ℕ) (J : V → V → ℝ) (g u : ℝ) (j : V) (t : Bool) (i : V) :
    spinSource (H o J g u) o g u j t i =
      g • spinK o j t i + u • (atSite j locZ * oddLine o (hubForce t) i) := by
  change atSite j locZ * sources o g u t i + _ = _
  rw [force_sum,spinK,torque_site,mul_add,mul_smul_comm,mul_smul_comm,smul_mul_assoc,smul_add]
  abel

namespace Levels

variable (L : Levels A) (w : Weights (Config V)) {a b : ℝ}

theorem bound_scaled {X : V → Op V} (h : Bound (L.cols w X) a) (hg : 0 ≤ g) :
    Bound (L.cols w (fun i => g • X i)) (g*a) := by
  have he : L.cols w (fun i => g • X i) = (g:ℂ) • L.cols w X := by
    ext t i
    simp [cols_apply,amp]
    ring
  rw [he]
  simpa only [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hg] using h.smul (g:ℂ)

theorem bound_hub (ho : Function.Injective o) (t : Bool) :
    Bound (L.cols w (oddLine o (hubForce t))) (1/2) := by
  apply L.bound_odd w ho (force_graded 0 1 t) (by norm_num)
  intro i
  rw [← show hubForce t = localForce 0 1 t by rfl,hubGram,lift_smul,lift_one,map_smul,
    smul_eq_mul,avg_one]
  norm_num

end Levels

end Kondo
