module

public import Kondo.MeshTime
public import Kondo.MeshScale

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Mesh

open Kondo.Flow

variable {n : ℕ} {dt T e β s : ℝ} {i j : Fin n}

theorem lap_vec (dt : ℝ) (u : Fin n → ℝ) (i : Fin n) :
    (lap n dt *ᵥ u) i = (1/dt)^2 * (u i - wrap i * u (finRotate n i)) +
      (1/dt)^2 * (u i - wrap ((finRotate n).symm i) * u ((finRotate n).symm i)) := by
  rw [lap_form,Matrix.smul_mulVec,Matrix.add_mulVec,Matrix.sub_mulVec,Matrix.sub_mulVec,
    one_mulVec,Pi.smul_apply,smul_eq_mul,Pi.add_apply,Pi.sub_apply,Pi.sub_apply,turn_vec,
    retreat_vec,mul_add]

theorem lap_peak (n : ℕ) (dt : ℝ) : Peak (lap n dt) (deltaT n dt) := by
  intro u v i h
  have hl := edge (b := 1/dt) (h (finRotate n i)) (wrap_sq i)
  have hr := (sq_nonneg _).trans (edge (b := 1/dt) (h ((finRotate n).symm i))
    (wrap_sq ((finRotate n).symm i)))
  rw [deltaT,Matrix.smul_mulVec,Matrix.sub_mulVec,one_mulVec,Pi.smul_apply,smul_eq_mul,
    Pi.sub_apply,turn_vec,lap_vec,lap_vec]
  linarith only [hl,hr]

theorem lap_gradient (n : ℕ) (dt : ℝ) (hs : 0 < s) :
    ‖deltaT n dt * green (lap n dt) s‖ ≤ 12/s :=
  (lap_peak _ _).gradient hs (lap_comm _ _)

end Mesh

end Kondo
