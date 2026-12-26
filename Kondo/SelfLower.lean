module

public import Kondo.DiagMin

@[expose] public section

noncomputable section

open Classical Matrix Finset
open MeasureTheory Filter Set Real
open scoped Topology
open scoped Matrix ComplexConjugate ComplexOrder

namespace Kondo

namespace Conduct

variable {V D : Type} [Fintype V] [Fintype D] {J : V → V → ℝ} {s z d b : ℝ}
  {f : V → D → V} {A B : Matrix V V ℂ}

variable {a x : ℝ}

def prim2 (a x : ℝ) := a^2 * primitive a x - x/(x^2+a^2)

theorem derive2 (ha : 0 < a) (x : ℝ) :
    HasDerivAt (prim2 a) ((x/(x^2+a^2))^2) x := by
  have h1 := (hasDerivAt_id' x).div (((hasDerivAt_id' x).pow 2).add_const (a^2))
    (by change x^2+a^2 ≠ 0; positivity)
  convert ((derive ha x).const_mul (a^2)).sub h1 using 1
  · rfl
  simp only [Pi.pow_apply,Nat.cast_ofNat,show (2:ℕ)-1=1 by decide,pow_one]
  field_simp
  ring

theorem limit2 (ha : 0 < a) : Tendsto (prim2 a) atTop (𝓝 (π/(4*a))) := by
  have h1 : Tendsto (fun x : ℝ => x/(x^2+a^2)) atTop (𝓝 0) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (tendsto_inv_atTop_zero (𝕜 := ℝ))
    · filter_upwards [eventually_gt_atTop (0:ℝ)] with x hx
      exact div_nonneg hx.le (by positivity)
    filter_upwards [eventually_gt_atTop (0:ℝ)] with x hx
    rw [← one_div,div_le_div_iff₀ (by positivity) hx]
    nlinarith
  rw [show π/(4*a) = a^2*(π/(4*a^3))-0 by field_simp; ring]
  exact ((prim_limit ha).const_mul (a^2)).sub h1

theorem self_from_moment (hj : ∀ i j, J i j = J j i) (hd : 0 < d) (ha : 0 < a)
    (x : V) (hz : (∑ j, (J x j)^2) ≤ a^2) :
    1/(8*a)-d/(2*π*a^2) ≤ freeK J d x x := by
  have ht := tail_integrable hj hd x x
  have hm (s : ℝ) (hs : s ∈ Ioi d) : (s/(s^2+a^2))^2 ≤ ‖freeR J s x x‖^2 :=
    pow_le_pow_left₀ (div_nonneg (hd.trans hs).le (by positivity)) (local_min hj (hd.trans hs) x ha hz) _
  have hi : IntegrableOn (fun s : ℝ => (s/(s^2+a^2))^2) (Ioi d) := by
    have hc : Continuous (fun s : ℝ => (s/(s^2+a^2))^2) := by fun_prop (disch := intro x; positivity)
    refine ht.mono' hc.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
    rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
    exact hm s hs
  have hh : prim2 a d ≤ d / a^2 := by
    unfold prim2
    apply (sub_le_self _ (by positivity)).trans
    exact (mul_le_mul_of_nonneg_left (prim_bound ha hd) (sq_nonneg a)).trans_eq (by field_simp)
  apply le_trans _ (cutoff_min hj hd x x)
  apply le_trans _ (div_le_div_of_nonneg_right (setIntegral_mono_on hi ht measurableSet_Ioi hm)
    (by positivity : 0 ≤ 2*π))
  rw [integral_Ioi_of_hasDerivAt_of_tendsto (derive2 ha d).continuousAt.continuousWithinAt
    (fun x _ => derive2 ha x) hi (limit2 ha)]
  apply le_trans _ (div_le_div_of_nonneg_right (sub_le_sub le_rfl hh) (by positivity))
  exact le_of_eq (by field_simp; ring)

end Conduct

end Kondo
