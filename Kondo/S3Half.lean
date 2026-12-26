module

public import Kondo.MeanExp

@[expose] public section

noncomputable section

open Classical Matrix Finset
open scoped Matrix

namespace Kondo

open Kondo.Flow

variable {V : Type} [Fintype V] {o : V → ℕ} {J K : V → V → ℝ} {η : V → ℝ}
  {A B : Op V} {g u a b : ℝ}

open MeasureTheory Filter Topology
open scoped Matrix.Norms.Operator

namespace Slab

variable {r : ℝ} {X : Op V}

variable (L : Levels A)

def coeff (i j : Config V) : Op V →L[ℝ] ℝ :=
  let f : Op V →ₗ[ℝ] ℝ :=
    { toFun := fun X => L.rep X i j
      map_add' := by simp
      map_smul' := by simp }
  ⟨f,f.continuous_of_finiteDimensional⟩

theorem exp_chart (x : ℝ) :
    L.rep (NormedSpace.exp (x • A)) = diagonal (fun i => Real.exp (x * L.e i)) := by
  let U : (Op V)ˣ := ⟨L.U,L.Uᵀ,L.right,L.left⟩
  have he : L.rep (NormedSpace.exp (x • A)) = NormedSpace.exp (L.rep (x • A)) :=
    (Matrix.exp_units_conj' U (x • A)).symm
  rw [he,map_smul,L.rep_self,← Matrix.diagonal_smul,Matrix.exp_diagonal]
  congr 1
  funext i
  rw [Pi.coe_exp,← Real.exp_eq_exp_ℝ,Pi.smul_apply,smul_eq_mul]

theorem motion_chart (X : Op V) (a t : ℝ) (i j : Config V) :
    coeff L i j (motion A X (a*t/2)) =
      Real.exp ((a*(L.e i - L.e j)/2)*t) * L.rep X i j := by
  change L.rep _ i j = _
  rw [motion,L.rep_mul,L.rep_mul,exp_chart,exp_chart,Matrix.mul_diagonal,Matrix.diagonal_mul]
  rw [mul_right_comm,← Real.exp_add]
  congr 2
  ring

theorem half_chart (X : Op V) (a : ℝ) (i j : Config V) :
    coeff L i j (halfLine A X a) =
      (∫ t in (0:ℝ)..1, Real.exp ((a*(L.e i - L.e j)/2)*t)) * L.rep X i j := by
  have hc : Continuous (fun t : ℝ => motion A X (a*t/2)) :=
    (motion_cont A X).comp (by fun_prop : Continuous (fun t : ℝ => a*t/2))
  rw [halfLine,Nat.cast_ofNat]
  refine ((coeff L i j).intervalIntegral_comp_comm
    (hc.intervalIntegrable (μ := volume) 0 1)).symm.trans ?_
  rw [← intervalIntegral.integral_mul_const]
  congr 1
  funext t
  exact motion_chart L X a t i j

theorem nest_chart (X : Op V) (n : ℕ) (i j : Config V) :
    L.rep (nest A n X) i j = (L.e i-L.e j)^n * L.rep X i j := by
  induction n with
  | zero => simp [nest]
  | succ n ih =>
    rw [nest_outer,comm_swap,map_neg,Matrix.neg_apply,L.gap_rep,ih,pow_succ]
    ring

end Slab

end Kondo
