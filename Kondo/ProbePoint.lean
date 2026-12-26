module

public import Kondo.ProbeRatio
public import Kondo.InfoOne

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

def correction (a : Config V → ℝ) (t : ℝ) := diagonal (fun i => a i*t-(a i)^2/2)

theorem add_price (a : Config V → ℝ) (t T : ℝ) (B : Op V) :
    probe a t (B+T • correction a t) =
      probe a t B + T • ((amp 0 t)^2 • diagonal
        (fun i => (tilt (a i) t)^2 * Real.log ((tilt (a i) t)^2))) := by
  rw [pair_eq,pair_eq,Matrix.mul_add,Matrix.add_mul,smul_add,mul_smul_comm,smul_mul_assoc,
    smul_comm ((amp 0 t)^2) T,correction,diagonal_mul_diagonal,diagonal_mul_diagonal]
  simp only [tilt_log]
  congr 3
  apply congrArg diagonal
  funext i
  ring

theorem grand_state (ha : Aᵀ = A) (ht : 0 < T) : State (gibbs A T false) := by
  obtain ⟨L⟩ := Levels.exists_of_symm ha
  rw [L.grand_eq ht]
  exact L.state T

theorem point (ha : Aᵀ = A) (hb : Bᵀ = B) (ht : 0 < T) (he : r ≤ free B T)
    (a : Config V → ℝ) (t : ℝ) :
    let ω := gibbs A T false
    let z := ω (massOp a t)
    (z-(amp 0 t)^2)*T + z*r ≤
      z*free A T - ω (massOp a t * A) + ω (probe a t (B + T • correction a t)) := by
  let d := fun i => tilt (a i) t
  have hh := Info.measured ha hb ht (d := d) (fun i => tilt_pos _ _)
  have hz : 0 ≤ gibbs A T false (diagonal fun i => d i^2) := by
    simpa only [diagonal_transpose,diagonal_mul_diagonal,sq] using
      (grand_state ha ht).2.2 (diagonal d)
  dsimp only at hh ⊢
  rw [add_price,pair_eq,mass_eq]
  simp only [map_add,map_smul,smul_mul_assoc,smul_eq_mul]
  have hp := sq_nonneg (amp 0 t)
  dsimp only [d] at hz hh
  linarith only [mul_le_mul_of_nonneg_left hh hp,
    mul_le_mul_of_nonneg_left he (mul_nonneg hp hz)]

end FilterSpin

end Kondo
