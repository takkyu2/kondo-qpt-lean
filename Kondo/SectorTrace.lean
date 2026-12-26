module

public import Kondo.SectorExp

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Sectors

open Fold Choi Thermo

variable {V S E : Type} [Fintype V] [Fintype S] [Fintype E] [DecidableEq S] [DecidableEq E]
  {o : V → ℕ} {J K : V → V → ℝ} {η : V → ℝ}
  {A B : Op V} {u T : ℝ}

theorem commute (X : Matrix S S ℝ) (Y : Matrix E E ℝ) :
    Commute (east S E Y) (west S E X) := by
  change ((1 : Matrix S S ℝ) ⊗ₖ Y)*(X ⊗ₖ (1 : Matrix E E ℝ)) =
    (X ⊗ₖ (1 : Matrix E E ℝ))*((1 : Matrix S S ℝ) ⊗ₖ Y)
  rw [← mul_kronecker_mul,← mul_kronecker_mul,mul_one,one_mul,mul_one,one_mul]

theorem trace_product (X : Matrix S S ℝ) (Y : Matrix E E ℝ) :
    trace (exp (east S E Y + west S E X)) * trace (1 : Matrix (S × E) (S × E) ℝ) =
      trace (exp (east S E Y))*trace (exp (west S E X)) := by
  rw [Matrix.exp_add_of_commute _ _ (commute X Y),west_exp,east_exp,
    ← mul_kronecker_mul,one_mul,mul_one,trace_kronecker,trace_kronecker,trace_kronecker]
  rw [show (1 : Matrix (S × E) (S × E) ℝ) =
    (1 : Matrix S S ℝ) ⊗ₖ (1 : Matrix E E ℝ) from one_kronecker_one.symm,trace_kronecker]
  ring

theorem transfer (f : (Config V → ℝ) ≃ₗ[ℝ] (S × E → ℝ))
    {X : Matrix S S ℝ} {Y : Matrix E E ℝ}
    (ha : iso f A = east S E Y) (hb : iso f B = west S E X) (T : ℝ) :
    trace (heat (A+B) T) * trace (1 : Op V) = trace (heat A T) * trace (heat B T) := by
  rw [← iso_trace f,← iso_trace f (1 : Op V),← iso_trace f (heat A T),← iso_trace f (heat B T)]
  simp only [heat,iso_exp,map_one,map_smul,map_add,ha,hb,smul_add]
  rw [← map_smul,← map_smul]
  exact trace_product _ _

end Sectors

end Kondo
