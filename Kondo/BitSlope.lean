module

public import Kondo.BitLinear
public import Kondo.PhysLeg
public import Kondo.SlabOperator

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Pulse

open Choi Fold Clifford Mirror

open MeasureTheory

variable {V : Type} [Fintype V] {A : Op V}

def dag (V : Type) [Fintype V] : Op V →L[ℝ] Op V :=
  let D : Op V →ₗ[ℝ] Op V := {
    toFun := Matrix.transpose
    map_add' := fun X Y => Matrix.transpose_add X Y
    map_smul' := fun _ _ => Matrix.transpose_smul _ _ }
  ⟨D,D.continuous_of_finiteDimensional⟩

theorem halfLine_t (ha : Aᵀ = A) (C : Op V) (a : ℝ) :
    Slab.halfLine A Cᵀ (-a) = (Slab.halfLine A C a)ᵀ := by
  have hc : Continuous (fun s : ℝ => Slab.motion A C (a*s/2)) :=
    (Slab.motion_cont _ _).comp (by fun_prop : Continuous (fun s : ℝ => a*s/2))
  have he := (dag V).intervalIntegral_comp_comm (hc.intervalIntegrable (μ := volume) 0 1)
  rw [Slab.halfLine,Slab.halfLine,Nat.cast_ofNat]
  refine Eq.trans ?_ he
  congr 1
  funext s
  change Slab.motion _ _ _ = (Slab.motion _ _ _)ᵀ
  simp only [Slab.motion,transpose_mul,← Matrix.exp_transpose,transpose_smul,ha,neg_mul,
    neg_div,neg_neg,mul_assoc]

theorem pair_sum (ha : Aᵀ = A) (o : V → ℕ) (a : ℝ) (w : V → ℝ) :
    (∑ j : Label V, strengths w j •
      ((Slab.halfLine A (leg o j) (-a))ᵀ * Slab.halfLine A (leg o j) (-a))) =
    (4 : ℝ) • (∑ i, w i • Slab.slab A o a i) := by
  rw [Fintype.sum_prod_type,Finset.smul_sum]
  apply sum_congr rfl
  intro i _
  simp only [Fintype.sum_prod_type,Fintype.sum_bool,leg,strengths,legSign,sig,
    Bool.false_eq_true,↓reduceIte,halfLine_t ha,transpose_transpose,Slab.slab,Nat.cast_ofNat,
    Slab.splitPair]
  module

theorem transfer_symm (o : V → ℕ) (A : Op V) (t : ℝ) (w : V → ℝ) :
    (stepOp o A t w)ᵀ = stepOp o A t w := by
  simp only [stepOp,word_sum,transpose_sum,transpose_smul,transpose_mul,transpose_transpose]

theorem step_vac (o : V → ℕ) (ha : Aᵀ = A) (t : ℝ) :
    stepOp o A t 0 = exp ((-t) • A) * exp ((-t) • A) := by
  have h : strengths (0 : V → ℝ) = 0 := by ext; simp [strengths]
  rw [stepOp,h,transfer_zero,← Matrix.exp_transpose,transpose_smul,transpose_neg,ha,
    smul_neg,neg_smul]

end Pulse

end Kondo
