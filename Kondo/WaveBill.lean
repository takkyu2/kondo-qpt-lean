module

public import Kondo.ModeTotal

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Infra

open Readout Real

variable {V : Type} [Fintype V] {K U : V → V → ℝ} {η e : V → ℝ}
  {ω : Op V →ₗ[ℝ] ℝ} {D N C δ q d m r x y z : ℝ}

/-- The part of the first moment left at the bottom of the spectrum. -/
def low (q d : ℝ) := max 0 (1-d-d/(2*q))

/-- Charge as much as the measurement permits, in each mode. -/
def takePart (q d : ℝ) := min (max 0 (1-d)) (d/(2*q))

def knob (q d : ℝ) := 1 - √(1-2*(q*takePart q d/d))

def bill (q d : ℝ) := knob q d * √d / q

theorem split (hq : 0 < q) (hd : 0 ≤ d) : 1-d ≤ low q d + takePart q d := by
  unfold low takePart
  have : 0 ≤ d/(2*q) := by positivity
  grind

theorem take_bound (hq : 0 < q) (hd : 0 ≤ d) :
    0 ≤ takePart q d ∧ takePart q d ≤ d/(2*q) ∧ takePart q d ≤ max 0 (1-d) :=
  ⟨le_min (le_max_left _ _) (by positivity),min_le_right _ _,min_le_left _ _⟩

theorem adjust (hq : 0 < q) (hd : 0 ≤ d) :
    0 ≤ knob q d ∧ knob q d ≤ 1 ∧ d*(knob q d - (knob q d)^2/2) = q*takePart q d := by
  obtain ⟨hb,hu,_⟩ := take_bound hq hd
  rcases hd.eq_or_lt with he|he
  · subst d
    simp [knob,takePart]
  have hw : q*takePart q d/d ≤ 1/2 := by
    rw [div_le_iff₀ he]
    rw [le_div_iff₀ (by positivity)] at hu
    linarith
  have h := Real.sq_sqrt (show 0 ≤ 1-2*(q*takePart q d/d) by linarith)
  have hn := Real.sqrt_nonneg (1-2*(q*takePart q d/d))
  have hm : 0 ≤ q*takePart q d/d := by positivity
  unfold knob
  refine ⟨by nlinarith,by linarith,?_⟩
  have hv := mul_div_cancel₀ (q*takePart q d) he.ne'
  linear_combination -d/2 * h + hv

theorem bill_nn (hq : 0 < q) (hd : 0 ≤ d) : 0 ≤ bill q d :=
  div_nonneg (mul_nonneg (adjust hq hd).1 (sqrt_nonneg _)) hq.le

end Infra

end Kondo
