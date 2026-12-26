module

public import Kondo.SpecTail

@[expose] public section

noncomputable section

open Classical Matrix Finset
open MeasureTheory Filter Topology
open scoped Matrix ComplexConjugate ComplexOrder

namespace Kondo

open Resp Levels

variable {V : Type} [Fintype V] {o : V → ℕ} {J : V → V → ℝ} {η : V → ℝ}
  {g u d s : ℝ} {A : Op V}

namespace Levels

variable {f h : ℝ → ℝ}

theorem tails_nonneg (hd : 0 < d) (hf : IntegrableOn f (Set.Ioi d))
    (hn : ∀ s, d < s → 0 ≤ f s) : 0 ≤ tails d f := by
  have hm : ∀ᵐ s ∂volume.restrict (Set.Ioi d), 0 ≤ f s := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
    exact hn s hs
  have hh : (∫ s in Set.Ioi (2*d), f s) ≤ ∫ s in Set.Ioi d, f s :=
    setIntegral_mono_set hf hm (Eventually.of_forall fun _ hs =>
      lt_trans (by linarith : d < 2*d) hs)
  rw [tails,Nat.cast_ofNat]
  exact div_nonneg (by linarith [integral_nonneg_of_ae hm]) Real.pi_pos.le

theorem tails_add (hd : 0 < d) (hf : IntegrableOn f (Set.Ioi d))
    (hh : IntegrableOn h (Set.Ioi d)) :
    tails d (fun s => f s + h s) = tails d f + tails d h := by
  have hs := Set.Ioi_subset_Ioi (show d ≤ 2*d by linarith)
  unfold tails
  simp only [Nat.cast_ofNat]
  rw [integral_add hf hh,integral_add (hf.mono_set hs) (hh.mono_set hs)]
  ring

theorem tails_sub (hd : 0 < d) (hf : IntegrableOn f (Set.Ioi d))
    (hh : IntegrableOn h (Set.Ioi d)) :
    tails d (fun s => f s - h s) = tails d f - tails d h := by
  have hs := Set.Ioi_subset_Ioi (show d ≤ 2*d by linarith)
  unfold tails
  simp only [Nat.cast_ofNat]
  rw [integral_sub hf hh,integral_sub (hf.mono_set hs) (hh.mono_set hs)]
  ring

theorem tails_scale (d a : ℝ) (f : ℝ → ℝ) : tails d (fun s => a*f s) = a*tails d f := by
  unfold tails
  simp only [Nat.cast_ofNat]
  rw [integral_const_mul,integral_const_mul]
  ring

theorem tails_abs (hd : 0 < d) (hf : IntegrableOn f (Set.Ioi d))
    (hh : IntegrableOn h (Set.Ioi d)) (hk : ∀ s, d < s → |f s| ≤ h s) :
    |tails d f| ≤ tails d h := by
  have h1 := tails_nonneg (f := fun s => h s + f s) hd (hh.add hf)
    (fun s hs => by linarith [(abs_le.mp (hk _ hs)).1])
  have h2 := tails_nonneg (f := fun s => h s - f s) hd (hh.sub hf)
    (fun s hs => by linarith [(abs_le.mp (hk _ hs)).2])
  rw [tails_add hd hh hf] at h1
  rw [tails_sub hd hh hf] at h2
  exact abs_le.mpr ⟨by linarith,by linarith⟩

theorem tails_sum {I : Type} [Fintype I] (hd : 0 < d) (F : I → ℝ → ℝ)
    (h : ∀ i, IntegrableOn (F i) (Set.Ioi d)) :
    tails d (fun s => ∑ i, F i s) = ∑ i, tails d (F i) := by
  have hs := Set.Ioi_subset_Ioi (show d ≤ 2*d by linarith)
  unfold tails
  simp only [Nat.cast_ofNat]
  rw [integral_finsetSum _ (fun i _ => h i),
    integral_finsetSum _ (fun i _ => (h i).mono_set hs),Finset.mul_sum,
    ← Finset.sum_sub_distrib,Finset.sum_div]

end Levels

def qSq (J : V → V → ℝ) (i : V) (s : ℝ) := ∑ y, ‖freeR J s y i‖ ^ 2

theorem qSq_len (J : V → V → ℝ) (i : V) (s : ℝ) :
    qSq J i s = len ((freeR J s).col i)^2 := (len_sq _).symm

theorem qSq_int (hj : ∀ i j, J i j = J j i) (hd : 0 < d) (i : V) :
    IntegrableOn (qSq J i) (Set.Ioi d) :=
  integrable_finsetSum _ (fun y _ => tail_integrable hj hd y i)

theorem qSq_div_int (hj : ∀ i j, J i j = J j i) (hd : 0 < d) (i : V) :
    IntegrableOn (fun s => qSq J i s / s) (Set.Ioi d) := by
  have hc : ContinuousOn (fun s => qSq J i s / s) (Set.Ioi d) := by
    intro t ht
    have hh : 0 < t := hd.trans ht
    apply ContinuousAt.continuousWithinAt
    have hq : ContinuousAt (qSq J i) t :=
      tendsto_finsetSum Finset.univ (fun y _ => ((free_cont hj hh y i).norm.pow 2).tendsto)
    exact hq.div continuousAt_id hh.ne'
  refine ((qSq_int hj hd i).div_const d).mono'
    (hc.aestronglyMeasurable measurableSet_Ioi) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  have hh : 0 < t := hd.trans ht
  have hn : 0 ≤ qSq J i t := sum_nonneg (fun _ _ => sq_nonneg _)
  rw [Real.norm_eq_abs,abs_of_nonneg (div_nonneg hn hh.le)]
  exact div_le_div_of_nonneg_left hn hd ht.le

end Kondo
