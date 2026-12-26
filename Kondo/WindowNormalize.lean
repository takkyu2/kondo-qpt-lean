module

public import Kondo.CubicBox

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Window

open Kondo.Cubic DOS Real
open scoped ComplexConjugate

variable {m n i j l N : ℕ} {x y z a b d : ℝ} {u w f : Cube m → ℝ}

variable {ω : Op (Cube m) →ₗ[ℝ] ℝ} {g T : ℝ}

theorem normalized_dir {V : Type} [Fintype V] [dv : DecidableEq V] (η v : V → ℝ)
    (ω : Op V →ₗ[ℝ] ℝ) (n : ℝ) (hn : 0 < n)
    (he : Readout.dir η v = (1/√n) • Kondo.M η) :
    Readout.mass η ω v = ω (Kondo.M η * Kondo.M η) / n := by
  have hi := Subsingleton.elim dv (fun i j : V => Classical.propDecidable (i=j))
  subst dv
  rw [Readout.mass,he,smul_mul_assoc,mul_smul_comm,map_smul,map_smul,smul_eq_mul,
    smul_eq_mul,← mul_assoc,← sq,div_pow,Real.sq_sqrt hn.le]
  ring

theorem zero_mode (ω : Op (Cube m) →ₗ[ℝ] ℝ) :
    magnet ω 0 = ω (Kondo.M cubeColor * Kondo.M cubeColor) / (Fintype.card (Cube m):ℝ) := by
  have he : Readout.dir cubeColor (basis (0:Cube m)) =
      (1/√(Fintype.card (Cube m):ℝ)) • (Kondo.M (V:=Cube m) cubeColor) := by
    simp only [Readout.dir,Kondo.M,basis,co,si,char_symm (0:Cube m),char_zero,
      Complex.one_re,Complex.one_im,add_zero,Finset.smul_sum,smul_smul]
  exact normalized_dir cubeColor _ ω _ (volume m) he

theorem normalized (hh : 0.0004 * (Fintype.card (Cube m):ℝ) ≤ magnet ω 0) :
    0.0004 ≤ ω (Kondo.M cubeColor * Kondo.M cubeColor) / (Fintype.card (Cube m):ℝ)^2 := by
  rw [zero_mode,le_div_iff₀ (volume m)] at hh
  rw [le_div_iff₀ (sq_pos_of_pos (volume m)),sq,← mul_assoc]
  exact hh

end Window

end Kondo
