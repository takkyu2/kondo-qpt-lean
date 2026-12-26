module

public import Kondo.WaveBill

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Gull

open Real

variable {h l n m k i j z : ℕ} {a b c d p r t w x y u v : ℝ}

/-- The shift leaves the physical exchange penalty at 0.00225 times the off-site mass. -/
def share (y : ℝ) := 1-y/1.3
def take (y : ℝ) := Infra.takePart (0.00225/1.3) (y/1.3)
def turn (y : ℝ) := Infra.knob (0.00225/1.3) (y/1.3)
def cost (y : ℝ) := turn y * √y / 0.00225
def bottom (y : ℝ) := Infra.low (0.00225/1.3) (y/1.3)

theorem parts (hy : 0 ≤ y) : 0 ≤ take y ∧ take y ≤ max 0 (share y) ∧ take y ≤ 1 := by
  obtain ⟨h1,_,h2⟩ := Infra.take_bound
    (by norm_num : 0 < (0.00225:ℝ)/1.3) (show 0 ≤ y/1.3 by positivity)
  refine ⟨h1,h2,h2.trans (max_le zero_le_one ?_)⟩
  exact sub_le_self _ (by positivity)

theorem knob (hy : 0 ≤ y) :
    0 ≤ turn y ∧ turn y ≤ 1 ∧ y*(turn y-turn y^2/2) = 0.00225*take y := by
  obtain ⟨h1,h2,h3⟩ := Infra.adjust (by norm_num : 0 < (0.00225:ℝ)/1.3)
    (show 0 ≤ y/1.3 by positivity)
  refine ⟨h1,h2,?_⟩
  unfold turn take
  norm_num at h3 ⊢
  linarith only [h3]

theorem accounting (hy : 0 ≤ y) :
    take y = cost y*√y-0.00225/2*(cost y)^2 ∧ 0.00225*(cost y)^2 ≤ 2*take y := by
  obtain ⟨h1,h2,h3⟩ := knob hy
  have h4 : turn y^2 ≤ turn y := by nlinarith
  unfold cost
  rw [div_mul_eq_mul_div,mul_assoc,Real.mul_self_sqrt hy,div_pow,mul_pow,Real.sq_sqrt hy]
  norm_num at h3 ⊢
  constructor <;> linarith only [h3,mul_le_mul_of_nonneg_right h4 hy]

theorem charge_sq (hy : 0 ≤ y) :
    (cost y)^2*(y-0.00225*take y-0.00225^2/4*(cost y)^2) = take y^2 := by
  have hh := (accounting hy).1
  rw [hh]
  linear_combination -(cost y)^2 * (Real.sq_sqrt hy)

theorem cap (hy : 0 ≤ y) : cost y ^ 2 ≤ 889 := by
  linarith only [(accounting hy).2,(parts hy).2.2]

theorem silent (hy : 0 ≤ y) (hs : share y ≤ 0) : cost y = 0 := by
  have hh := (parts hy).2.1
  rw [max_eq_left hs] at hh
  nlinarith only [hh,(accounting hy).2]

end Gull

end Kondo
