module

public import Kondo.WindowSelect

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

theorem sum_fee (h : Size m d) (hv : ∀ k, energy (kernel m d) k * f k^2/2 ≤
    off m d * stepSize * surcharge d k) :
    ∑ k, energy (kernel m d) k * f k^2/2 ≤
      off m d * stepSize * (0.24596*(Fintype.card (Cube m):ℝ)) := by
  have hh := surcharge_bound h
  rw [τ,div_le_iff₀ (volume m)] at hh
  apply (sum_le_sum fun k _ => hv k).trans
  rw [← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left hh (mul_pos (off_pos h) step_pos).le

theorem bill (h : Size m d) {g : ℝ} (hg : 0 < g) (hl : g ≤ 1/2^62) :
    0.05328*exchangeErrorScale g ≤ off m d * stepSize * 0.00083 := by
  unfold stepSize
  linarith only [tiny hg hl,h.off.1]

theorem separate (h : Size m d) (h₁ : (∑ k, f k) = (Fintype.card (Cube m):ℝ)/4)
    (h₂ : (∑ k, low screen d a k*f k) ≤ f 0 + 0.00058*(Fintype.card (Cube m):ℝ))
    (h₃ : (∑ k, multiplier d a k * f k) ≤ off m d * stepSize * 2.1 * (∑ k, p d k * f k) +
      off m d * stepSize * (0.24596*(Fintype.card (Cube m):ℝ)) +
      off m d * stepSize * 0.0009 * (Fintype.card (Cube m):ℝ)) :
    0.0004 * (Fintype.card (Cube m):ℝ) ≤ f 0 := by
  have hp := mul_pos (off_pos h) step_pos
  have hv := (volume m).le
  have h₄ : (∑ k, target d a k*f k) ≤ 2.1 * (∑ k, p d k * f k) +
      (0.24596+0.0009)*(Fintype.card (Cube m):ℝ) := by
    apply (mul_le_mul_iff_right₀ hp).mp
    simp only [multiplier,mul_assoc,← Finset.mul_sum] at h₃
    linarith only [h₃]
  simp only [target,sub_mul,add_mul,one_mul,mul_assoc,sum_sub_distrib,sum_add_distrib,
    ← Finset.mul_sum] at h₄
  linarith only [h₄,h₁,h₂,hv]

end Window

end Kondo
