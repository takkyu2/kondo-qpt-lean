module

public import Kondo.ArrowMirror
public import Kondo.ArrowFlat
public import Kondo.ArrowSeam

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Arrows

open Pulse Mirror Growth

variable {V W : Type} [Fintype V] [Fintype W] {l r : W → V}
  {o : V → ℕ} {J K : V → V → ℝ} {η : V → ℝ} {σ : W → ℝ}
  {g u a t ε : ℝ} {f b c : V × V → ℝ}

theorem smooth {n m h : ℕ} (hn : n+3 = 4*m+6+h) (hh : h ≤ 3)
    {o : Honey n → ℕ} {f : Honey n × Honey n → ℝ} (p : Mild o (honeyJ n) g u a)
    (ht : 0 < t) (hsf : Skew f) (hf : Small f) :
    ∃ z, Small z ∧ debit o (honeyJ n) honeyColor g u a z ≤
      debit o (honeyJ n) honeyColor g u a f + t*(3*Fintype.card (Honey n)) ∧
      t*cost (honeyJ n) z ≤ 3*(t+2*priceCost a)*(96*((n:ℝ)+3)) := by
  let J := honeyJ n
  obtain ⟨z,hz,hm⟩ := exists_min_image (pool f)
    (fun z => debit o J honeyColor g u a z + t*cost J z) ⟨f,start hsf⟩
  have hz' := hf.inherit hz
  refine ⟨z,hz',?_,?_⟩
  · have hi : 0 ≤ cost J z := sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _
    have h := mul_le_mul_of_nonneg_left (hf.cost_le (J := honeyJ n) (fun i => (honey_sq i).le)) ht.le
    unfold J at *
    linarith only [hm f (start hsf),mul_nonneg ht.le hi,h]
  obtain ⟨d,hd⟩ := balance z
  have q := strip_mild hn d p
  have hp := honey_bip n
  have hq := strip_bip hn d 1
  have hs : sparse (honeyJ n) := fun i => (honey_sq i).le
  have hk := strip_sq hn d
  obtain ⟨y,hy,hy',he,hflat⟩ := minimize q hq hk (strip_symm hn d 0) ht (mem_filter.mp hz).2 hz'
  have hyf := nested hz hy
  obtain ⟨B,hB,hb⟩ := bad_rows hn d hh
  have hc := price_seam q p hq hp hk hs hz' B hb
  have hc' := price_seam p q hp hq hs hk hy' B (fun i hi j => (hb i hi j).symm)
  have hr := mul_le_mul_of_nonneg_left hB (by unfold priceCost; positivity : 0 ≤ priceCost a)
  have hw := mul_le_mul_of_nonneg_left (flat_cost hn d hh y hy' hflat) ht.le
  have hv := mul_le_mul_of_nonneg_left
    ((mul_le_mul_of_nonneg_left (rest hn d z) (by norm_num : (0:ℝ) ≤ 3)).trans hd) ht.le
  unfold J at hm
  linarith only [hm y hyf,he,hc,hc',hr,hw,hv]

end Arrows

end Kondo
