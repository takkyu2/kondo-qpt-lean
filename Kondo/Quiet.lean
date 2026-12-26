module

public import Kondo.Means

@[expose] public section

noncomputable section

open Classical Matrix Finset
open MeasureTheory Filter Topology
open scoped Matrix ComplexConjugate ComplexOrder

namespace Kondo

open Resp Kondo.Flow

variable {V : Type} [Fintype V] {o : V → ℕ} {J : V → V → ℝ} {g u : ℝ}
  {A : Op V} {T b d m : ℝ}

structure Quiet (o : V → ℕ) (t : Bool) (B : Op V) : Prop where
  sym : Bᵀ = B
  sq : B * B = (1/4:ℝ) • 1
  idle : ∀ i, B * c o i t = c o i t * B

theorem quiet_z (o : V → ℕ) (j : V) (t : Bool) : Quiet o t (atSite j locZ) :=
  ⟨by simp, by rw [← lift_mul,z_square,lift_smul,lift_one],fun i => z_c o j i t⟩

theorem n_even : EvenLocal (nBar false) := by
  rw [EvenLocal,parityQ,charge_square]
  simp +decide [nBar,lower,mul_add,add_mul,mul_sub,sub_mul,transpose_add,E_mul]
  module

theorem n_square : nBar false * nBar false = (1/4:ℝ) • (1:Atom) := by
  simp +decide [nBar,lower,transpose_add,mul_add,add_mul,mul_sub,sub_mul,E_mul]
  module

theorem nn_charge : (lower true)ᵀ * lower true * nBar false =
    (1/2:ℝ) • (charge * charge) - (1/4:ℝ) • 1 + (1/2:ℝ) • nBar false := by
  rw [charge_square,nBar,identity8]
  simp +decide [lower,mul_add,add_mul,mul_sub,sub_mul,transpose_add,transpose_sub,E_mul]
  module

theorem quiet_n (o : V → ℕ) (j : V) : Quiet o true (atSite j (nBar false)) := by
  refine ⟨by simp,by rw [← lift_mul,n_square,lift_smul,lift_one],?_⟩
  intro i
  by_cases h : j = i
  · subst j
    have he : nBar false * lower true = lower true * nBar false := nBar_lower true
    rw [c,← mul_assoc,← jw_here,mul_assoc,← lift_mul,he,lift_mul,mul_assoc]
  exact site_even_c o h n_even true

variable {B : Op V} {t : Bool}

theorem Quiet.gram (h : Quiet o t B) (ho : Function.Injective o) (i : V) :
    anti (B * c o i t)ᵀ (B * c o i t) = (1/4:ℝ) • (1:Op V) := by
  have he : B * (c o i t)ᵀ = (c o i t)ᵀ * B := by
    simpa only [transpose_mul,h.sym] using congrArg Matrix.transpose (h.idle i).symm
  rw [transpose_mul,h.sym,anti,mul_assoc,← mul_assoc B B,h.sq,h.idle,
    mul_assoc (c o i t) B,← mul_assoc B (c o i t)ᵀ,he,mul_assoc (c o i t)ᵀ,h.sq]
  rw [smul_mul_assoc,one_mul,mul_smul_comm,mul_smul_comm,mul_one,mul_smul_comm,← smul_add]
  exact congrArg ((1/4:ℝ) • ·) (by simpa [Kondo.anti] using electrons_anti ho i i t)

theorem Quiet.anti (h : Quiet o t B) (ho : Function.Injective o) (i j : V) :
    Kondo.anti (B * c o i t)ᵀ (c o j t) = (if i=j then 1 else 0) * B := by
  rw [← electrons_anti ho i j t,transpose_mul,h.sym,Kondo.anti,Kondo.anti,add_mul,
    mul_assoc,h.idle j,mul_assoc,mul_assoc]

end Kondo
