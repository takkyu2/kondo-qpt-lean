module

public import Kondo.EdgeAngle
public import Kondo.CubeFour
public import Kondo.HoneyFour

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

theorem angle_integral (ha : 0 < a) (d : ℝ) :
    (∫ s in Ioi d, (1/(s^2+a^2))^2) = π/(4*a^3) - primitive a d :=
  integral_Ioi_of_hasDerivAt_of_nonneg (derive ha d).continuousAt.continuousWithinAt
    (fun s _ => derive ha s) (fun _ _ => sq_nonneg _) (prim_limit ha)

theorem edge_from_moment (hj : ∀ i j, J i j = J j i) (hd : 0 < d) (ha : 0 < a)
    (x y : V) (he : ∀ s > 0, 1/(s^2+a^2) ≤ ‖freeR J s y x‖) :
    1/(8*a^3)-d/(2*π*a^4) ≤ freeK J d y x := by
  have ht := tail_integrable hj hd y x
  have hm (s : ℝ) (hs : s ∈ Ioi d) : (1/(s^2+a^2))^2 ≤ ‖freeR J s y x‖^2 :=
    pow_le_pow_left₀ (by positivity) (he _ (hd.trans hs)) _
  have hi : IntegrableOn (fun s : ℝ => (1/(s^2+a^2))^2) (Ioi d) := by
    have hc : Continuous (fun s : ℝ => (1/(s^2+a^2))^2) := by fun_prop (disch := intro x; positivity)
    refine ht.mono' hc.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
    rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
    exact hm s hs
  apply le_trans _ (cutoff_min hj hd y x)
  apply le_trans _ (div_le_div_of_nonneg_right (setIntegral_mono_on hi ht measurableSet_Ioi hm)
    (by positivity : 0 ≤ 2*π))
  rw [angle_integral ha d]
  apply le_trans _ (div_le_div_of_nonneg_right (sub_le_sub le_rfl (prim_bound ha hd)) (by positivity))
  exact le_of_eq (by field_simp; ring)

theorem honey_weight (n : ℕ) (hd : 0 < d) (hu : d ≤ 1/10000) (x : Honey n) (e : Axis) :
    0.0111 ≤ freeK (honeyJ n) d (honeyStep x e) x := by
  apply le_trans _ (edge_from_moment honey_symm hd (a := 2.237) (by norm_num)
    x (honeyStep x e) fun s hs => le_trans
      (div_le_div_of_nonneg_left zero_le_one (by positivity) (by linarith)) (honey_nearest x e hs))
  rw [le_sub_comm,div_le_iff₀ (by positivity)]
  linarith [pi_gt_three]

theorem cube_weight (m : ℕ) (hd : 0 < d) (hu : d ≤ 1/10000) (x : Cube m) (e : Six) :
    0.0067 ≤ freeK (cubeJ m) d (step x e) x := by
  apply le_trans _ (edge_from_moment cube_symm hd (a := 2.646) (by norm_num)
    x (step x e) fun s hs => le_trans
      (div_le_div_of_nonneg_left zero_le_one (by positivity) (by linarith)) (cube_nearest x e hs))
  rw [le_sub_comm,div_le_iff₀ (by positivity)]
  linarith [pi_gt_three]

end Conduct

end Kondo
