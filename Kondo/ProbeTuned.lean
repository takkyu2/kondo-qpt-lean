module

public import Kondo.Meter
public import Kondo.ReadMode
public import Kondo.ThermoTangent

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace FilterSpin

open Thermo MeasureTheory

variable {V : Type} [Fintype V] {I : Type} [Fintype I]
  {A B X Y : Op V} {ω : Op V →ₗ[ℝ] ℝ} {a : Config V → ℝ}
  {q : Config V → ℝ → ℝ} {c d r s t T : ℝ}

open Readout

variable {K J : V → V → ℝ} {η : V → ℝ} (F G : I → V → ℝ)

def budget (η : V → ℝ) (F : I → V → ℝ) := ∑ k, (dir η (F k))^2

def tuned (K : V → V → ℝ) (η : V → ℝ) (F G : I → V → ℝ) (T : ℝ) :=
  wash (Readout.read F η) univ (rkky K η) - gain K η F G + (T/2) • budget η F

theorem budget_eq (η : V → ℝ) :
    budget η F = diagonal (fun x => ∑ k, (Readout.read F η k x)^2) := by
  simp only [budget,dir,diag_M,Readout.read,sq,diagonal_mul_diagonal,Readout.diag_sum]

def result (K : V → V → ℝ) (η : V → ℝ) (F G : I → V → ℝ) (T : ℝ) :=
  diagonal (fun x => adjusted K η x (Readout.drive G (fun k => Readout.read F η k x)) +
    ∑ k, (Readout.fee K (G k) + T/2*(Readout.read F η k x)^2))

theorem result_eq (K : V → V → ℝ) (η : V → ℝ) (T : ℝ) :
    result K η F G T = -gain K η F G + (T/2) • budget η F + (∑ k, Readout.fee K (G k)) • (1 : Op V) := by
  rw [result,budget_eq,← diag_gain,← diagonal_smul,← diagonal_one,
    ← diagonal_smul,diagonal_add,diagonal_add]
  apply congrArg diagonal
  funext i
  simp only [Pi.smul_apply,smul_eq_mul,mul_one,sum_add_distrib,← Finset.mul_sum]
  ring

theorem tuned_eq (K : V → V → ℝ) (η : V → ℝ) (T : ℝ) :
    wash (Readout.read F η) univ (rkky K η) + result K η F G T =
      tuned K η F G T + (∑ k, Readout.fee K (G k)) • (1 : Op V) := by
  rw [result_eq,tuned]
  abel

end FilterSpin

end Kondo
