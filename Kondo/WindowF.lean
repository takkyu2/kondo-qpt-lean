module

public import Kondo.CutFermi

@[expose] public section

noncomputable section

open Classical Matrix Finset
open MeasureTheory Filter Topology
open scoped Matrix ComplexConjugate ComplexOrder

namespace Kondo

def bias (y : ℝ) :=
  2 * Real.arctan y - Real.arctan (y/2) -
    Real.pi/2 * (1 - (1+y^2)⁻¹)

def tilt (y : ℝ) := 6 * (1+y^2) - Real.pi*y*(4+y^2)

theorem bias_deriv (y : ℝ) :
    HasDerivAt bias (tilt y / ((1+y^2)^2 * (4+y^2))) y := by
  have hi := (((hasDerivAt_id' y).pow 2).const_add 1).inv
    (by dsimp; positivity)
  have hh := (((Real.hasDerivAt_arctan y).const_mul 2).sub
    (((hasDerivAt_id' y).div_const 2).arctan)).sub
    ((hi.const_sub 1).const_mul (Real.pi/2))
  convert hh using 1
  · rfl
  simp only [tilt,Pi.pow_apply]
  field_simp
  ring

theorem tilt_down {x y : ℝ} (hx : 0 ≤ x) (h : x ≤ y) : tilt y ≤ tilt x := by
  have hy := hx.trans h
  have hp : 0 ≤ Real.pi * (4+x^2+x*y+y^2) - 6*(x+y) := by
    nlinarith [mul_le_mul_of_nonneg_right Real.pi_gt_three.le
      (by positivity : 0 ≤ 4+x^2+x*y+y^2),sq_nonneg (x-1),sq_nonneg (y-1)]
  unfold tilt
  linarith [mul_nonneg (sub_nonneg.mpr h) hp]

theorem bias_end : Tendsto bias atTop (𝓝 0) := by
  have ha : Tendsto Real.arctan atTop (𝓝 (Real.pi/2)) :=
    Real.tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds
  have hb : Tendsto (fun y : ℝ => Real.arctan (y/2)) atTop (𝓝 (Real.pi/2)) :=
    ha.comp (tendsto_id.atTop_div_const (by norm_num : (0:ℝ)<2))
  have hc : Tendsto (fun y : ℝ => (1+y^2)⁻¹) atTop (𝓝 0) :=
    (tendsto_atTop_add_const_left _ 1 (tendsto_pow_atTop (by decide : 2 ≠ 0))).inv_tendsto_atTop
  convert ((ha.const_mul 2).sub hb).sub ((hc.const_sub 1).const_mul (Real.pi/2)) using 2
  · rfl
  ring

theorem bias_nonneg {y : ℝ} (hy : 0 ≤ y) : 0 ≤ bias y := by
  have hc : Continuous bias := continuous_iff_continuousAt.mpr fun x => (bias_deriv x).continuousAt
  have hd : Differentiable ℝ bias := fun x => (bias_deriv x).differentiableAt
  rcases le_total 0 (tilt y) with h|h
  · have hm : MonotoneOn bias (Set.Icc 0 y) := by
      apply monotoneOn_of_deriv_nonneg (convex_Icc _ _) hc.continuousOn hd.differentiableOn
      intro x hx
      obtain ⟨ha,hb⟩ := Set.mem_Icc.mp (interior_subset hx)
      rw [(bias_deriv x).deriv]
      exact div_nonneg (h.trans (tilt_down ha hb)) (by positivity)
    have hh := hm (Set.left_mem_Icc.mpr hy) (Set.right_mem_Icc.mpr hy) hy
    simpa [bias] using hh
  have hm : AntitoneOn bias (Set.Ici y) := by
    apply antitoneOn_of_deriv_nonpos (convex_Ici _) hc.continuousOn hd.differentiableOn
    intro x hx
    rw [(bias_deriv x).deriv]
    exact div_nonpos_of_nonpos_of_nonneg ((tilt_down hy (interior_subset hx)).trans h)
      (by positivity)
  exact le_of_tendsto bias_end ((eventually_ge_atTop y).mono fun _ hg =>
    hm (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hg) hg)

end Kondo
