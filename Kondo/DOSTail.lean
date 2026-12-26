module

public import Kondo.ModeDens

@[expose] public section

noncomputable section

open Classical Matrix Finset
open MeasureTheory Filter Topology
open scoped Matrix ComplexConjugate ComplexOrder

namespace Kondo

namespace DOS

open Levels

variable {V D : Type} [Fintype V] [Fintype D] {J : V → V → ℝ} {g s r P : ℝ}

def weak (g r : ℝ) := 1 / max g r

theorem weak_nn (hg : 0 < g) (r : ℝ) : 0 ≤ weak g r :=
  div_nonneg zero_le_one (hg.le.trans (le_max_left _ _))

theorem weak_sa (hg : 0 < g) (r : ℝ) : g*(g^2+r^2)⁻¹ ≤ weak g r := by
  rw [weak,← div_eq_mul_inv,div_le_div_iff₀ (by positivity)
    (lt_of_lt_of_le hg (le_max_left _ _))]
  rcases le_total g r with h|h
  · rw [max_eq_right h]
    nlinarith [sq_nonneg (g-r)]
  rw [max_eq_left h]
  nlinarith [sq_nonneg r]

def ceiling (r s : ℝ) := 2/(s+r)^2

theorem ceil_int (hg : 0 < g) (hr : 0 ≤ r) :
    IntegrableOn (ceiling r) (Set.Ioi g) ∧
    (∫ s in Set.Ioi g, ceiling r s) ≤ 2*weak g r := by
  let F := fun s : ℝ => -2/(s+r)
  have ht : Tendsto F atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_right atTop r tendsto_id)
  have hd (x : ℝ) (hx : g ≤ x) : HasDerivAt F (ceiling r x) x := by
    have hp : 0 < x+r := by linarith
    convert (hasDerivAt_const x (-2:ℝ)).div ((hasDerivAt_id' x).add_const r) hp.ne' using 1
    simp [ceiling]
  have hi := integrableOn_Ioi_deriv_of_nonneg (hd g le_rfl).continuousAt.continuousWithinAt
    (fun x hx => hd x (le_of_lt hx)) (fun _ _ => by unfold ceiling; positivity) ht
  refine ⟨hi,?_⟩
  rw [integral_Ioi_of_hasDerivAt_of_tendsto' (fun x h => hd x h) hi ht]
  dsimp only [F,weak]
  rw [zero_sub,neg_div,neg_neg,← mul_div_assoc,mul_one]
  exact div_le_div_of_nonneg_left (by norm_num) (hg.trans_le (le_max_left _ _))
    (max_le (le_add_of_nonneg_right hr) (le_add_of_nonneg_left hg.le))

theorem pole_ceil (hs : 0 < s) (hr : 0 ≤ r) :
    (s^2 + r^2)⁻¹ ≤ ceiling r s := by
  rw [ceiling,← one_div,div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith [sq_nonneg (s-r)]

theorem avg_mono {f h : D → ℝ} (hh : ∀ k, f k ≤ h k) : avg f ≤ avg h :=
  div_le_div_of_nonneg_right (sum_le_sum fun i _ => hh i) (by positivity)

theorem avg_scale (a : ℝ) (f : D → ℝ) : a * avg f = avg (fun k => a * f k) := by
  rw [avg,avg,← Finset.mul_sum,mul_div_assoc]

end DOS

end Kondo
