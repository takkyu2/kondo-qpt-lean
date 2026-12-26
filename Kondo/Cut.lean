module

public import Kondo.FreeBound

@[expose] public section

noncomputable section

open Classical Matrix Finset
open MeasureTheory Filter Set

namespace Kondo

variable {V : Type} [Fintype V]

def freeTail (J : V → V → ℝ) (d : ℝ) (i j : V) : ℝ :=
  ∫ s in Set.Ioi d, ‖freeR J s i j‖^2

def freeK (J : V → V → ℝ) (d : ℝ) (i j : V) : ℝ :=
  (((2:ℕ):ℝ) * freeTail J d i j - freeTail J (((2:ℕ):ℝ)*d) i j) / (((2:ℕ):ℝ)*Real.pi)

def bubbleTail (J : V → V → ℝ) (d : ℝ) (i j : V) : ℝ :=
  ∫ s in Set.Ioi d, (freeR J s i j * freeR J s j i).re

def bubbleK (J : V → V → ℝ) (d : ℝ) (i j : V) : ℝ :=
  (((2:ℕ):ℝ) * bubbleTail J d i j - bubbleTail J (((2:ℕ):ℝ)*d) i j) / (((2:ℕ):ℝ)*Real.pi)

variable {J : V → V → ℝ} {η : V → ℝ} {d : ℝ}

theorem tail_integrable (h : ∀ i j, J i j = J j i) (hd : 0 < d) (i j : V) :
    IntegrableOn (fun s => ‖freeR J s i j‖^2) (Ioi d) := by
  have hc : ContinuousOn (fun s => ‖freeR J s i j‖^2) (Ioi d) := by
    intro s hs
    exact ((free_cont h (hd.trans hs) i j).norm.pow 2).continuousWithinAt
  refine (integrableOn_Ioi_rpow_of_lt (a := -2) (by norm_num) hd).mono'
    (hc.aestronglyMeasurable measurableSet_Ioi) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
  have h0 : 0 < s := hd.trans hs
  rw [Real.rpow_neg h0.le, Real.rpow_two, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  exact free_point h h0 i j

theorem integral_col (h : ∀ i j, J i j = J j i) (hd : 0 < d) (j : V) :
    (∑ i, freeTail J d i j) ≤ 1/d := by
  have hm (i : V) (_ : i ∈ Finset.univ) := tail_integrable h hd i j
  unfold freeTail
  rw [← integral_finsetSum _ hm]
  apply le_trans (setIntegral_mono_on (integrable_finsetSum _ hm)
    (integrableOn_Ioi_rpow_of_lt (a := -2) (by norm_num) hd) measurableSet_Ioi
    (fun s hs => ?_))
  · rw [integral_Ioi_rpow_of_lt (by norm_num : (-2 : ℝ) < -1) hd]
    norm_num [Real.rpow_neg hd.le, one_div]
  · have h0 : 0 < s := hd.trans hs
    rw [Real.rpow_neg h0.le, Real.rpow_two]
    exact free_col h h0 j

theorem tail_nonneg (J : V → V → ℝ) (d : ℝ) (i j : V) : 0 ≤ freeTail J d i j :=
  integral_nonneg fun _ => sq_nonneg _

theorem tail_pos (h : ∀ i j, J i j = J j i) (hd : 0 < d) {i j : V} (hne : i ≠ j)
    (he : J i j ≠ 0) : 0 < freeTail J d i j := by
  let b := ∑ k, ‖(hopping J * hopping J) i k‖
  let r := max d (b / |J i j|)
  have sub : Ioi r ⊆ Function.support (fun s => ‖freeR J s i j‖^2) ∩ Ioi d := by
    intro s hs
    have hsd := lt_of_le_of_lt (le_max_left _ _) (show r < s from hs)
    have hs0 : 0 < s := hd.trans hsd
    have hn := (div_lt_iff₀ (abs_pos.mpr he)).mp (lt_of_le_of_lt (le_max_right _ _) (show r < s from hs))
    refine ⟨?_, hsd⟩
    have hq := free_edge_tail h hs0 hne
    have hbf : b * s⁻¹ < |J i j| := by
      rw [← div_eq_mul_inv, div_lt_iff₀ hs0]
      linarith
    change ‖freeR J s i j‖^2 ≠ 0
    intro hz
    have hz' := sq_eq_zero_iff.mp hz
    rw [hz', mul_zero, zero_add] at hq
    exact (not_lt_of_ge hq) hbf
  apply (setIntegral_pos_iff_support_of_nonneg_ae
    (ae_of_all _ fun s => sq_nonneg _) (tail_integrable h hd i j)).mpr
  apply lt_of_lt_of_le _ (measure_mono sub)
  exact isOpen_Ioi.measure_pos volume Set.nonempty_Ioi

theorem cutoff_min (h : ∀ i j, J i j = J j i) (hd : 0 < d) (i j : V) :
    freeTail J d i j / (2*Real.pi) ≤ freeK J d i j := by
  have hm : freeTail J (2*d) i j ≤ freeTail J d i j :=
    setIntegral_mono_set (tail_integrable h hd i j)
      (ae_of_all _ fun _ => sq_nonneg _) (Filter.Eventually.of_forall fun _ hx =>
        lt_trans (by linarith : d < 2*d) hx)
  apply div_le_div_of_nonneg_right _ (by positivity)
  norm_num
  linarith

theorem cutoff_col (h : ∀ i j, J i j = J j i) (hd : 0 < d) (j : V) :
    (∑ i, freeK J d i j) ≤ 1 / (Real.pi*d) := by
  unfold freeK
  rw [← Finset.sum_div, Finset.sum_sub_distrib, ← Finset.mul_sum]
  have hn := sum_nonneg (s := Finset.univ) fun i _ => tail_nonneg J (2*d) i j
  have hcol := integral_col h hd j
  apply le_trans (div_le_div_of_nonneg_right
    (show 2*(∑ i, freeTail J d i j) - (∑ i, freeTail J (2*d) i j) ≤ 2*(1/d) by linarith)
    (by positivity : 0 ≤ 2*Real.pi))
  exact le_of_eq (by field_simp)

theorem bubble_tail (h : ∀ i j, J i j = J j i) (hb : bipartite J η) (hd : 0 < d) (i j : V) :
    bubbleTail J d i j = -(η i * η j) * freeTail J d i j := by
  unfold bubbleTail freeTail
  rw [← integral_const_mul]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro s hs
  simp only [bubble_sign h hb (hd.trans hs), Complex.mul_re, Complex.neg_re,
    Complex.ofReal_re, Complex.neg_im, Complex.ofReal_im, neg_zero, mul_zero, sub_zero]

/-- Exact staggered sign and an integrable uniform column bound at any positive cutoff. -/
theorem cutoff_kernel (h : ∀ i j, J i j = J j i) (hb : bipartite J η) (hd : 0 < d) :
    (∀ i j, bubbleK J d i j = -(η i * η j) * freeK J d i j) ∧
    (∀ i j, 0 ≤ freeK J d i j) ∧
    (∀ i j, J i j ≠ 0 → 0 < freeK J d i j) ∧
    (∀ j, (∑ i, freeK J d i j) ≤ 1/(Real.pi*d)) := by
  refine ⟨?_, ?_, ?_, cutoff_col h hd⟩
  · intro i j
    rw [bubbleK, freeK, bubble_tail h hb hd, bubble_tail h hb (by positivity)]
    ring
  · intro i j
    exact (div_nonneg (tail_nonneg J d i j) (by positivity)).trans (cutoff_min h hd i j)
  · intro i j he
    have hne : i ≠ j := by
      rintro rfl
      have hi := hb.2 i i he
      nlinarith [hb.1 i]
    exact (div_pos (tail_pos h hd hne he) (by positivity)).trans_le (cutoff_min h hd i j)

end Kondo
