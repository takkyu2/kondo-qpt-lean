module

public import Kondo.Recovery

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

/-- Half-interval average. A negative a reverses the orientation of imaginary time. -/
def halfLine (A X : Op V) (a : ℝ) :=
  ∫ t in (0:ℝ)..1, motion A X (a*t/((2:ℕ):ℝ))

theorem mean_exp (x : ℝ) :
    HasSum (fun n : ℕ => x^n / (n+1).factorial)
      (∫ t in (0:ℝ)..1, Real.exp (x*t)) := by
  let f := fun n : ℕ => x^n / n.factorial
  have h : HasSum f (Real.exp x) := by
    simpa only [NormedSpace.expSeries_apply_eq',smul_eq_mul,← Real.exp_eq_exp_ℝ,
      f,div_eq_inv_mul] using NormedSpace.expSeries_hasSum_exp (𝕂 := ℝ) x
  by_cases hx : x = 0
  · subst x
    simp only [zero_mul,Real.exp_zero,intervalIntegral.integral_const,sub_zero,one_smul]
    convert hasSum_ite_eq (0:ℕ) (1:ℝ) using 1
    ext n
    cases n <;> simp
  have hd (t : ℝ) (_ : t ∈ Set.uIcc (0:ℝ) 1) :
      HasDerivAt (fun s => Real.exp (x*s) / x) (Real.exp (x*t)) t := by
    convert (((hasDerivAt_id' t).const_mul x).exp.div_const x) using 1
    simp [hx]
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    ((show Continuous (fun t => Real.exp (x*t)) by fun_prop).intervalIntegrable _ _)
  simp only [mul_one,mul_zero,Real.exp_zero,← sub_div] at he
  rw [he]
  rw [← hasSum_nat_add_iff' 1] at h
  rw [sum_range_one,show f 0 = 1 by simp [f]] at h
  convert h.div_const x using 1
  ext n
  simp only [f,pow_succ]
  field_simp

theorem motion_cont (A X : Op V) : Continuous (motion A X) := by
  unfold motion
  fun_prop

end Slab

end Kondo
