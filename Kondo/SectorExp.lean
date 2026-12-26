module

public import Kondo.ThermoFree
public import Kondo.KronMap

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

def west (S E : Type) [DecidableEq E] [Fintype E] [Fintype S] [DecidableEq S] :
    Matrix S S ℝ →ₐ[ℝ] Matrix (S × E) (S × E) ℝ where
  toFun A := A ⊗ₖ (1 : Matrix E E ℝ)
  map_one' := one_kronecker_one
  map_mul' A B := by simp only [← mul_kronecker_mul,mul_one]
  map_zero' := zero_kronecker _
  map_add' _ _ := add_kronecker _ _ _
  commutes' r := by
    simp only [Algebra.algebraMap_eq_smul_one,smul_kronecker,one_kronecker_one]

def east (S E : Type) [DecidableEq E] [Fintype E] [Fintype S] [DecidableEq S] :
    Matrix E E ℝ →ₐ[ℝ] Matrix (S × E) (S × E) ℝ where
  toFun A := (1 : Matrix S S ℝ) ⊗ₖ A
  map_one' := one_kronecker_one
  map_mul' A B := by simp only [← mul_kronecker_mul,mul_one]
  map_zero' := kronecker_zero _
  map_add' _ _ := kronecker_add _ _ _
  commutes' r := by
    simp only [Algebra.algebraMap_eq_smul_one,kronecker_smul,one_kronecker_one]

theorem west_exp (X : Matrix S S ℝ) :
    exp (west S E X) = exp X ⊗ₖ (1 : Matrix E E ℝ) :=
  (NormedSpace.map_exp (west S E) (west S E).toLinearMap.continuous_of_finiteDimensional X).symm

theorem east_exp (X : Matrix E E ℝ) :
    exp (east S E X) = (1 : Matrix S S ℝ) ⊗ₖ exp X :=
  (NormedSpace.map_exp (east S E) (east S E).toLinearMap.continuous_of_finiteDimensional X).symm

end Sectors

end Kondo
