module

public import Kondo.TableDerivative
public import Kondo.TablePiece
public import Kondo.ThermoFree

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Gas

open Kondo.Flow

variable {V : Type} [Fintype V] {o : V → ℕ} {J : V → V → ℝ}
  {A B : Op V} {T : ℝ}
variable {η : V → ℝ} {g h dt : ℝ} {n : ℕ} {E : Levels (oneBody J)}
  {L : Slot V n → Slot V n → ℝ}

def rowStep (T : ℝ) (n : ℕ) := (1/T)/n

def sliceOp (o : V → ℕ) (J : V → V → ℝ) (η : V → ℝ) (g T h : ℝ) (n : ℕ) :=
  matrixProduct o J η g h (rowStep T n) n

theorem grid_limit (o : V → ℕ) (J : V → V → ℝ) (η : V → ℝ) (g T h : ℝ) :
    Tendsto (sliceOp o J η g T h) atTop (𝓝 (heat (H o J g 0 - h • M η) T)) := by
  have hx := lie_product ((-1/T) • kinetic o J)
    (fun i => (-1/T) • localHeat η g h i)
  rw [← Finset.smul_sum,← smul_add,local_sum] at hx
  refine hx.congr' (Eventually.of_forall fun n => ?_)
  change (exp (((1:ℝ)/n) • ((-1/T) • kinetic o J)) *
    blocks (fun i => (-1/T) • localHeat η g h i) (siteList V) (1/n))^n =
      matrixProduct o J η g h (rowStep T n) n
  have he : ((1:ℝ)/n)*(-1/T) = -rowStep T n := by unfold rowStep;ring
  simp only [blocks,smul_smul,he,matrixProduct,piece]

theorem trace_limit (o : V → ℕ) (J : V → V → ℝ) (η : V → ℝ) (g T h : ℝ) (Y : Op V) :
    Tendsto (fun n => trace (sliceOp o J η g T h n * Y)) atTop
      (𝓝 (trace (heat (H o J g 0 - h • M η) T * Y))) := by
  have ht : Continuous (fun X : Op V => trace (X*Y)) := by
    simp only [Matrix.trace,Matrix.diag_apply,Matrix.mul_apply]
    fun_prop
  exact ht.continuousAt.tendsto.comp (grid_limit o J η g T h)

theorem part_limit (o : V → ℕ) (J : V → V → ℝ) (η : V → ℝ) (g T h : ℝ) :
    Tendsto (fun n => trace (sliceOp o J η g T h n)) atTop
      (𝓝 (trace (heat (H o J g 0 - h • M η) T))) := by
  simpa using trace_limit o J η g T h 1

theorem heat_pos (o : V → ℕ) (hj : ∀ i j, J i j = J j i) (η : V → ℝ) (g T h : ℝ) :
    0 < trace (heat (H o J g 0 - h • M η) T) := by
  exact Thermo.positive (by rw [transpose_sub,H_trans _ _ _ _ hj,transpose_smul,M_trans]) _

def approxMean (o : V → ℕ) (J : V → V → ℝ) (η : V → ℝ) (g T h : ℝ) (Y : Op V) (n : ℕ) :=
  trace (sliceOp o J η g T h n * Y) / trace (sliceOp o J η g T h n)

theorem mean_limit (o : V → ℕ) (hj : ∀ i j, J i j = J j i) (η : V → ℝ) (g T h : ℝ)
    (Y : Op V) : Tendsto (approxMean o J η g T h Y) atTop
      (𝓝 (gibbs (H o J g 0 - h • M η) T false Y)) := by
  simpa only [approxMean,gibbs,partitionQ,LinearMap.coe_mk,AddHom.coe_mk,selectQ,
    Bool.false_eq_true,↓reduceIte,one_mul,mul_one] using! (trace_limit o J η g T h Y).div
      (part_limit o J η g T h) (heat_pos o hj η g T h).ne'

end Gas

end Kondo
