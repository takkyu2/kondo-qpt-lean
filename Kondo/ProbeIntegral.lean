module

public import Kondo.ProbeRatio
public import Kondo.ProbeMean
public import Kondo.ThermoTrial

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

theorem basic : Expected (fun t => (amp 0 t)^2) 1 := by
  simpa [overlap,sq] using! product_mean 0 0 1

theorem expect_mass (a : Config V → ℝ) (ω : Op V →ₗ[ℝ] ℝ) :
    Expected (fun t => ω (massOp a t)) (ω 1) := by
  apply Expected.matrix (P := massOp a)
  intro i j
  by_cases he : i = j
  · subst j
    simp only [massOp,diagonal_apply_eq,Matrix.one_apply_eq]
    simpa [overlap,sq] using! product_mean (a i) (a i) 1
  simp [massOp,he,Expected]

theorem expect_mul (a : Config V → ℝ) (ω : Op V →ₗ[ℝ] ℝ) (A : Op V) :
    Expected (fun t => ω (massOp a t*A)) (ω A) := by
  let L : Op V →ₗ[ℝ] ℝ :=
    { toFun := fun X => ω (X*A)
      map_add' := by intros; simp [add_mul]
      map_smul' := by intros; simp }
  change Expected (fun t => L (massOp a t)) (ω A)
  rw [show ω A = L 1 by change ω A = ω (1*A); rw [one_mul]]
  exact expect_mass a L

end FilterSpin

end Kondo
