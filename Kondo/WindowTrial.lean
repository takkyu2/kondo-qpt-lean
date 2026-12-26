module

public import Kondo.WindowGrant

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Window

open Kondo.Cubic DOS Real Routes CWalk
open scoped ComplexConjugate

variable {m n i j l N : ℕ} {x y z a b d : ℝ} {u w f : Cube m → ℝ}

theorem trial {s : ℝ} (hu : x < 1) (hs : 0 < s)
    (hg : (y + 0.0523*s)^2 ≤ 2*s*charge x*(1-x))
    (hh : 0 ≤ stepSize*(y + 0.0523*s)/(1-x))
    (he : stepSize*(y + 0.0523*s)/(1-x) ≤ 0.36) :
    let z := stepSize*(y + 0.0523*s)/(1-x)
    ∃ f v : ℝ, f^2 = stepSize*s ∧
      stepSize*y ≤ (1-x)*(f*v-(f*v)^2/2)-0.0523*f^2 ∧
      (1-x)*v^2/2 ≤ stepSize*(charge x*(1+z)^2) := by
  intro z
  let f := Real.sqrt (stepSize*s)
  have hz : z*(1-x) = stepSize*(y+0.0523*s) := div_mul_cancel₀ _ (sub_pos.mpr hu).ne'
  have hp := step_pos
  have hf : 0 < f := by unfold f; positivity
  have hf' : f^2 = stepSize*s := Real.sq_sqrt (by positivity)
  refine ⟨f,z*(1+z)/f,hf',?_,?_⟩
  · rw [mul_div_cancel₀ _ hf.ne',hf']
    have h₁ : (1+z)^2 ≤ 2 := by
      have h₁ : 0 ≤ z := hh
      have h₂ : z ≤ 0.36 := he
      nlinarith only [h₁,h₂]
    have h₂ : z ≤ z*(1+z) - (z*(1+z))^2/2 := by
      linarith only [mul_le_mul_of_nonneg_left h₁ (sq_nonneg z)]
    linarith only [hz,mul_le_mul_of_nonneg_left h₂ (sub_pos.mpr hu).le]
  · have hc := sub_pos.mpr hu
    rw [div_pow,hf']
    have hh' : (1-x)*z^2 ≤ stepSize^2*(2*s*charge x) := by
      apply (mul_le_mul_iff_right₀ hc).mp
      rw [show (1-x)*((1-x)*z^2) = (z*(1-x))^2 by ring,hz,mul_pow]
      linarith only [mul_le_mul_of_nonneg_left hg (sq_nonneg stepSize)]
    rw [mul_pow]
    field_simp
    linarith only [mul_le_mul_of_nonneg_right hh' (sq_nonneg (1+z))]

end Window

end Kondo
