module

public import Kondo.Tail2

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology

namespace Kondo

namespace Plane

/-- The finite-support bilinear estimate needed for a mixed correlation.
This is an operator norm bound for convolution by d. -/
def Test (d : Pt → ℝ) (K : ℝ) : Prop :=
  ∀ (x : Pt) (s t : Finset Pt) (a b : Pt → ℝ),
    (∑ i ∈ s, ∑ j ∈ t, a i * b j * d (x+i-j))^2 ≤
      K^2 * (∑ i ∈ s, a i ^ 2) * (∑ j ∈ t, b j ^ 2)

def Grad (f : Pt → ℝ) (K : ℝ) : Prop :=
  0 ≤ K ∧ ∀ a, Test (fun x => f (x + unitStep a) - f x) K

variable {d f : Pt → ℝ} {K : ℝ} {R : ℕ}

theorem Test.row (h : Test d K) : Summable (fun i => d i ^ 2) := by
  apply summable_of_sum_le (c := K^2) (fun _ => sq_nonneg _)
  intro s
  have hh := h 0 s {0} d (fun _ => 1)
  simp only [one_pow,sum_singleton,mul_one,zero_add,sub_zero,← sq] at hh
  by_contra! hf
  have hx := mul_lt_mul_of_pos_right hf ((sq_nonneg _).trans_lt hf)
  nlinarith

theorem Test.vanish (h : Test d K) : Tendsto d cofinite (𝓝 0) := by
  apply (tendsto_zero_iff_abs_tendsto_zero _).mpr
  simpa only [Function.comp_def,Real.sqrt_sq_eq_abs,Real.sqrt_zero] using
    (Real.continuous_sqrt.tendsto _).comp h.row.tendsto_cofinite_zero

theorem Test.smear (h : Test d K) (hk : 0 ≤ K) (R : ℕ) (x : Pt) :
    |Kondo.smear R d x| ≤ K/(R:ℝ)^2 := by
  have hh := h x (square R) (square R) (fun _ => 1) (fun _ => 1)
  simp only [one_pow,sum_const,nsmul_eq_mul,size,Nat.cast_pow,mul_one,one_mul] at hh
  have hb : |∑ i ∈ square R, ∑ j ∈ square R, d (x+i-j)| ≤ K * (R:ℝ)^2 := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [sq_abs,mul_pow,sq ((R:ℝ)^2),← mul_assoc]
    exact hh
  unfold Kondo.smear meanSq
  rw [← Finset.sum_div,abs_div,abs_div,abs_of_nonneg (sq_nonneg (R:ℝ))]
  by_cases hr : R = 0
  · simp [hr]
  exact div_le_div_of_nonneg_right ((div_le_iff₀ (by positivity : 0 < (R:ℝ)^2)).mpr hb)
    (sq_nonneg _)

theorem Grad.control (h : Grad f K) : Control f K := by
  refine ⟨h.1,fun R _ a x => ?_⟩
  have he := (h.2 a).smear h.1 R x
  rw [← smooth_change]
  simpa only [smear,avg_sub] using he

theorem Grad.vanish (h : Grad f K) (a : Bool) :
    Tendsto (fun x => f (x + unitStep a) - f x) cofinite (𝓝 0) :=
  (h.2 a).vanish

end Plane

end Kondo
