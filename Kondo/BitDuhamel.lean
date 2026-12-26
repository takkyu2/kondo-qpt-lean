module

public import Kondo.BitWord
public import Kondo.BitDeriv
public import Kondo.SlabOperator

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Pulse

open Choi Fold

open MeasureTheory

variable {T I : Type} [Fintype T] [Fintype I] [DecidableEq I] (o : T → ℕ)
    (A : Matrix I I ℝ) (C : T → Matrix I I ℝ)

theorem single_integral (i : T) (t : ℝ) :
    historyOp o A C t (singleBit i) =
      t • ∫ s in (0:ℝ)..1, exp ((s*t) • A) * C i * exp (((1-s)*t) • A) := by
  have hh (s : ℝ) (_ : s ∈ Set.uIcc (0:ℝ) 1) :=
    divided_deriv (row_single o A C i) (row_empty o A C)
      (V := port I (down T)) (by rw [row,port_id,ite_eq_left rfl]) t s
  have hc : Continuous (fun s : ℝ =>
      (-t) • (exp ((s*t) • A) * C i * exp (((1-s)*t) • A))) := by fun_prop
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt hh (hc.intervalIntegrable _ _)
  rw [intervalIntegral.integral_smul] at he
  simp only [one_mul,sub_self,zero_mul,zero_smul,exp_zero,Matrix.mul_one,row_zero,
    mul_zero,sub_zero,zero_sub,neg_smul,neg_inj] at he
  rw [historyOp,half,← Matrix.mul_assoc]
  exact he.symm

variable {V : Type} [Fintype V]

theorem exponential_leg (H B : Op V) (s t : ℝ) :
    exp ((s*t) • (-H)) * B * exp (((1-s)*t) • (-H)) =
      Slab.motion H B ((-(2*t))*s/2) * exp ((-t) • H) := by
  have hh : (-(2*t))*s/2 = -(s*t) := by ring
  rw [Slab.motion,hh,neg_neg,Matrix.mul_assoc _ (exp ((s*t) • H)),
    ← Matrix.exp_add_of_commute _ _ (((Commute.refl H).smul_left _).smul_right _),
    ← add_smul,smul_neg,← neg_smul,smul_neg,← neg_smul,show -((1-s)*t) = s*t + -t by ring]

theorem leg_formula (H : Op V) (F : T → Op V) (i : T) (t : ℝ) :
    historyOp o (-H) F t (singleBit i) =
      t • (Slab.halfLine H (F i) (-(2*t)) * exp ((-t) • H)) := by
  rw [single_integral,Slab.halfLine,Nat.cast_ofNat]
  simp_rw [exponential_leg]
  let f := fun s : ℝ => Slab.motion H (F i) ((-(2*t))*s/2)
  have hc : Continuous f := (Slab.motion_cont _ _).comp
    (by fun_prop : Continuous (fun s : ℝ => (-(2*t))*s/2))
  let L := window (1 : Op V) (exp ((-t) • H))
  have he := L.intervalIntegral_comp_comm (hc.intervalIntegrable (μ := volume) 0 1)
  have hl (X : Op V) : L X = X * exp ((-t) • H) := by
    change 1 * X * _ = _
    rw [one_mul]
  apply congrArg (t • ·)
  refine Eq.trans ?_ (he.trans (hl _))
  congr 1
  funext s
  exact (hl (f s)).symm

end Pulse

end Kondo
