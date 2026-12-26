module

public import Kondo.QuartDerivative
public import Kondo.TableThermal
public import Kondo.GasStatic

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Gas.Hub

open Kondo.Flow

open Kondo.Wick Kondo.Gas

variable {V : Type} [Fintype V] {o : V → ℕ} {J : V → V → ℝ}
  {A B : Op V} {T : ℝ}
variable {η : V → ℝ} {g u h dt : ℝ} {n : ℕ} {E : Levels (oneBody J)}
  {L : Slot V n → Slot V n → ℝ}

def scale (V : Type) [Fintype V] (u T : ℝ) :=
  Real.exp ((1/T) * ((Fintype.card V:ℝ) * (u/2)))

def sliceOp (o : V → ℕ) (J : V → V → ℝ) (η : V → ℝ) (g u T h : ℝ) (n : ℕ) :=
  matrixProduct o J η g u h (rowStep T n) n

theorem grid_limit (o : V → ℕ) (J : V → V → ℝ) (η : V → ℝ) (g u T h : ℝ) :
    Tendsto (sliceOp o J η g u T h) atTop
      (𝓝 (scale V u T • heat (H o J g u - h • M η) T)) := by
  let R := fun t : ℝ => exp ((-t) • kinetic o J) * piece η g u h t
  have hx : HasDerivAt R (-kinetic o J + ∑ i, tangent η g u h i) 0 := by
    simpa [R,smul_neg,neg_smul] using! (hasDerivAt_exp_smul_const (-kinetic o J) (0:ℝ)).mul
      (piece_deriv η g u h)
  let P := fun t : ℝ => R (t*(1/T))
  have hp : HasDerivAt P ((1/T) • (-kinetic o J + ∑ i, tangent η g u h i)) 0 := by
    have he := (hasDerivAt_id' (0:ℝ)).mul_const (1/T)
    have hi : HasDerivAt R (-kinetic o J + ∑ i, tangent η g u h i) (0*(1/T)) := by simpa using hx
    simpa [P,Function.comp_def] using! hi.scomp (0:ℝ) he
  have ht := product_limit hp (by simp [P,R])
  rw [tangent_sum,smul_sub,smul_smul,sub_eq_add_neg,← neg_smul,← neg_div,Polymer.exp_shift] at ht
  refine ht.congr' (Eventually.of_forall fun n => ?_)
  simp only [P,R,sliceOp,matrixProduct,show (1:ℝ)/n*(1/T) = rowStep T n by unfold rowStep;ring]

theorem trace_limit (o : V → ℕ) (J : V → V → ℝ) (η : V → ℝ) (g u T h : ℝ) (Y : Op V) :
    Tendsto (fun n => trace (sliceOp o J η g u T h n * Y)) atTop
      (𝓝 (scale V u T * trace (heat (H o J g u - h • M η) T * Y))) := by
  have ht : Continuous (fun X : Op V => trace (X*Y)) := by
    simp only [Matrix.trace,Matrix.diag_apply,Matrix.mul_apply]
    fun_prop
  simpa only [Function.comp_def,smul_mul_assoc,trace_smul,smul_eq_mul] using!
    ht.continuousAt.tendsto.comp (grid_limit o J η g u T h)

theorem part_limit (o : V → ℕ) (J : V → V → ℝ) (η : V → ℝ) (g u T h : ℝ) :
    Tendsto (fun n => trace (sliceOp o J η g u T h n)) atTop
      (𝓝 (scale V u T * trace (heat (H o J g u - h • M η) T))) := by
  simpa using trace_limit o J η g u T h 1

theorem heat_pos (o : V → ℕ) (hj : ∀ i j, J i j = J j i) (η : V → ℝ) (g u T h : ℝ) :
    0 < scale V u T * trace (heat (H o J g u - h • M η) T) :=
  mul_pos (Real.exp_pos _) (Thermo.positive
    (by rw [transpose_sub,H_trans _ _ _ _ hj,transpose_smul,M_trans]) _)

def approxMean (o : V → ℕ) (J : V → V → ℝ) (η : V → ℝ) (g u T h : ℝ) (Y : Op V) (n : ℕ) :=
  trace (sliceOp o J η g u T h n * Y) / trace (sliceOp o J η g u T h n)

theorem mean_limit (o : V → ℕ) (hj : ∀ i j, J i j = J j i) (η : V → ℝ) (g u T h : ℝ)
    (Y : Op V) : Tendsto (approxMean o J η g u T h Y) atTop
      (𝓝 (gibbs (H o J g u - h • M η) T false Y)) := by
  have hs : scale V u T ≠ 0 := (Real.exp_pos _).ne'
  simpa only [approxMean,gibbs,partitionQ,LinearMap.coe_mk,AddHom.coe_mk,selectQ,mul_div_mul_left _ _ hs,
    Bool.false_eq_true,↓reduceIte,one_mul,mul_one] using! (trace_limit o J η g u T h Y).div
      (part_limit o J η g u T h) (heat_pos o hj η g u T h).ne'

end Gas.Hub

end Kondo
