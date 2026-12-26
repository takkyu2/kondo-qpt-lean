module

public import Kondo.ProbeScan
public import Kondo.ProbeTuned
public import Kondo.ThermoMirror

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

theorem tuned_symm (K : V → V → ℝ) (η : V → ℝ) (T : ℝ) :
    (tuned K η F G T)ᵀ = tuned K η F G T := by
  have hs : (wash (Readout.read F η) univ (rkky K η) + result K η F G T)ᵀ =
      wash (Readout.read F η) univ (rkky K η) + result K η F G T := by
    rw [result,transpose_add,diagonal_transpose,wash_trans (rkky_trans _ _)]
  rw [tuned_eq,transpose_add,transpose_smul,transpose_one] at hs
  exact add_right_cancel hs

theorem estimate (ht : 0 < T)
    (hc : ∀ f, free (rkky K η) T ≤ free (bentSpin K η f) T) :
    free (rkky K η) T ≤ free (tuned K η F G T) T + ∑ k, Readout.fee K (G k) := by
  have hp (y : I → ℝ) : free (rkky K η) T ≤
      free (rkky K η + diagonal (fun x => adjusted K η x (Readout.drive G y))) T := by
    rw [← bent_form]
    exact hc _
  have hh := FilterSpin.full (rkky_trans K η) ht (Readout.read F η) (Readout.quad K η G) hp
  change free (rkky K η) T ≤
    free (wash (Readout.read F η) univ (rkky K η) + result K η F G T) T at hh
  rw [tuned_eq] at hh
  have hs := tuned_symm F G K η T
  have he := Thermo.tangent hs (show (tuned K η F G T + (∑ k, Readout.fee K (G k)) • (1 : Op V))ᵀ =
      _ by rw [transpose_add,hs,transpose_smul,transpose_one]) ht
  rw [add_sub_cancel_left,map_smul,smul_eq_mul,(grand_state hs ht).1,mul_one] at he
  exact hh.trans he

theorem cube_spin (m : ℕ) (hd : 0 < d) (ht : 0 < T) (F G : I → Cube m → ℝ) :
    let K := freeK (cubeJ m) d
    free (rkky K cubeColor) T ≤ free (tuned K cubeColor F G T) T + ∑ k, Readout.fee K (G k) :=
  estimate F G ht (Thermo.cube m hd ht)

end FilterSpin

end Kondo
