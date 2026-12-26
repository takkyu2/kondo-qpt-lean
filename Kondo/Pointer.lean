module

public import Kondo.CubeReflect

@[expose] public section

noncomputable section

open Classical Matrix Finset
open scoped Matrix NNReal
open MeasureTheory ProbabilityTheory Real

namespace Kondo

namespace Readout

variable {I T : Type} [Fintype I] [Fintype T]

def amp (a t : ℝ) := √(((√(2*π)) : ℝ)⁻¹) * exp (-((t-a)^2)/4)
def overlap (a b : ℝ) := exp (-((a-b)^2)/8)

theorem product (a b t : ℝ) :
    amp a t * amp b t = overlap a b * gaussianPDFReal ((a+b)/2) 1 t := by
  unfold amp overlap gaussianPDFReal
  simp only [NNReal.coe_one,mul_one]
  rw [mul_mul_mul_comm,← sq,Real.sq_sqrt (by positivity),← exp_add,mul_left_comm,
    ← exp_add]
  congr 2
  ring

theorem square (a t : ℝ) : amp a t * amp a t = gaussianPDFReal a 1 t := by
  rw [product,show (a+a)/2=a by ring]
  simp [overlap]

theorem product_mean (a b c : ℝ) :
    Integrable (fun t => amp a t * amp b t * c) ∧
    (∫ t, amp a t * amp b t * c) = overlap a b * c := by
  simp_rw [product]
  constructor
  · exact ((integrable_gaussianPDFReal _ _).const_mul _).mul_const _
  rw [integral_mul_const, integral_const_mul,integral_gaussianPDFReal_eq_one _ one_ne_zero,mul_one]

theorem mean2 (a : ℝ) : (∫ t : ℝ, t^2 ∂gaussianReal a 1) = a^2+1 := by
  have hp := variance_eq_sub (memLp_id_gaussianReal' (μ := a) (v := 1) 2 (by simp))
  simp only [Pi.pow_apply,id_eq,variance_id_gaussianReal,NNReal.coe_one,integral_id_gaussianReal] at hp
  linarith

theorem poly_mean (a b c d : ℝ) :
    Integrable (fun t => amp a t * amp a t * (b + c*t + d*t^2)) ∧
    (∫ t, amp a t * amp a t * (b + c*t + d*t^2)) = b + c*a + d*a^2 + d := by
  have hi : MemLp (fun x : ℝ => x) 2 (gaussianReal a 1) :=
    memLp_id_gaussianReal' 2 (by simp)
  have hc := (hi.integrable (by norm_num)).const_mul c
  have hd := hi.integrable_sq.const_mul d
  have hb : Integrable (fun _ => b) (gaussianReal a 1) := integrable_const _
  simp_rw [square]
  constructor
  · have hu := (hb.add hc).add hd
    rw [gaussianReal_of_var_ne_zero _ one_ne_zero,
      integrable_withDensity_iff (measurable_gaussianPDF _ _)
        (ae_of_all _ fun _ => gaussianPDF_lt_top)] at hu
    simpa [Pi.add_apply,mul_comm] using hu
  have hv := integral_gaussianReal_eq_integral_smul (μ := a) (v := 1)
    (f := fun t : ℝ => b+c*t+d*t^2) one_ne_zero
  simp only [smul_eq_mul] at hv
  have hab : Integrable (fun t => b+c*t) (gaussianReal a 1) := hb.add hc
  rw [← hv,integral_add hab hd,integral_add hb hc]
  rw [integral_const_mul c (fun t : ℝ => t),integral_id_gaussianReal]
  simp only [integral_const_mul,integral_const,probReal_univ,one_smul,mean2]
  ring

end Readout

end Kondo
