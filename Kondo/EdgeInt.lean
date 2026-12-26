module

public import Kondo.Edge

@[expose] public section

noncomputable section

open Classical Matrix Finset
open MeasureTheory Filter Set

namespace Kondo

variable {V : Type} [Fintype V] {J : V → V → ℝ} {s d z : ℝ}

theorem tail_poly (a : ℝ) (ha : 0 < a) :
    IntegrableOn (fun t : ℝ => ((1 - a/t)/t^2)^2) (Ioi a) ∧
    (∫ t : ℝ in Ioi a, ((1 - a/t)/t^2)^2) = 1 / (30*a^3) := by
  have h4 := integrableOn_Ioi_rpow_of_lt (a := -4) (by norm_num) ha
  have h5 := (integrableOn_Ioi_rpow_of_lt (a := -5) (by norm_num) ha).const_mul (2*a)
  have h6 := (integrableOn_Ioi_rpow_of_lt (a := -6) (by norm_num) ha).const_mul (a^2)
  have he : (fun t : ℝ => ((1 - a/t)/t^2)^2) =ᵐ[volume.restrict (Ioi a)]
      fun t => t ^ (-4 : ℝ) - 2*a*t^(-5 : ℝ) + a^2*t^(-6 : ℝ) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have h0 := ha.trans ht
    simp only [Real.rpow_neg h0.le, Real.rpow_ofNat]
    field_simp
    ring
  refine ⟨((h4.sub h5).add h6).congr he.symm, ?_⟩
  have h45 : Integrable (fun t : ℝ => t ^ (-4:ℝ) - 2*a*t^(-5:ℝ)) (volume.restrict (Ioi a)) :=
    h4.sub h5
  rw [integral_congr_ae he, integral_add h45 h6, integral_sub h4 h5,
    integral_const_mul, integral_const_mul, integral_Ioi_rpow_of_lt (by norm_num : (-4:ℝ) < -1) ha,
    integral_Ioi_rpow_of_lt (by norm_num : (-5:ℝ) < -1) ha,
    integral_Ioi_rpow_of_lt (by norm_num : (-6:ℝ) < -1) ha]
  norm_num [Real.rpow_neg ha.le]
  field_simp
  ring

/-- Even signed hoppings have a box-independent nearest-neighbour lower bound. -/
theorem edge_lower (h : ∀ i j, J i j = J j i) (hr : ∀ i, (∑ k, (J i k)^2) ≤ z)
    (hd : 0 < d) (hdz : d ≤ z/2) {i j : V} (hij : i ≠ j) (he : |J i j| = 1) :
    2/(15*Real.pi*z^3) ≤ freeK J d i j := by
  have ha := hd.trans_le hdz
  have hz : 0 < z := by linarith
  have hmin : freeTail J (z/2) i j ≤ freeTail J d i j :=
    setIntegral_mono_set (tail_integrable h hd i j) (ae_of_all _ fun _ => sq_nonneg _)
      (Filter.Eventually.of_forall fun _ h => lt_of_le_of_lt hdz h)
  have hb : 1/(30*(z/2)^3) ≤ freeTail J (z/2) i j := by
    rw [← (tail_poly _ ha).2]
    apply setIntegral_mono_on (tail_poly _ ha).1 (tail_integrable h ha i j) measurableSet_Ioi
    intro s hs
    have hs0 : 0 < s := ha.trans hs
    have h1 : z/2/s ≤ 1 := (div_le_one hs0).mpr (le_of_lt hs)
    refine pow_le_pow_left₀ (div_nonneg (sub_nonneg.mpr h1) (sq_nonneg _)) ?_ 2
    apply (div_le_iff₀ (by positivity)).mpr
    have hw := sharp_edge h hs0 hr hij
    rw [he] at hw
    rw [div_div]
    linarith
  apply le_trans _ (cutoff_min h hd i j)
  refine le_trans (le_of_eq ?_) (div_le_div_of_nonneg_right (hb.trans hmin)
    (show 0 ≤ 2*Real.pi by positivity))
  field_simp
  ring

theorem honey_edge_lower (L : ℕ) (d : ℝ) (hd : 0 < d) (hdz : d ≤ 3/2)
    (x : Honey L) (a : Fin 3) :
    2/(405*Real.pi) ≤ bubbleK (honeyJ L) d x (honeyStep x a) := by
  have he : honeyJ L x (honeyStep x a) = 1 := bonds_at _ _ x (honey_inj x) a
  have hi : x ≠ honeyStep x a := fun hh => by rw [← hh, honey_zero] at he; norm_num at he
  have hk := cutoff_kernel honey_symm (honey_bip L) hd
  rw [hk.1, honey_bipartite, mul_neg, (honey_bip L).1, neg_neg, one_mul]
  convert edge_lower honey_symm (fun i => (honey_sq i).le) hd hdz hi (by simp [he]) using 1
  ring

theorem cube_edge_lower (m : ℕ) (d : ℝ) (hd : 0 < d) (hdz : d ≤ 3)
    (x : Cube m) (a : Axis × Bool) :
    1/(1620*Real.pi) ≤ bubbleK (cubeJ m) d x (step x a) := by
  have he : |cubeJ m x (step x a)| = 1 := by
    rw [edgeSign, ← Real.sqrt_sq_eq_abs, sq, gauge_sq, Real.sqrt_one]
  have hk := cutoff_kernel cube_symm (cube_bip m) hd
  rw [hk.1, cube_bipartite, mul_neg, (cube_bip m).1, neg_neg, one_mul]
  convert edge_lower cube_symm (fun i => (cube_sq i).le) hd (by linarith)
    (Ne.symm (cube_no_loop x a)) he using 1
  ring

end Kondo
