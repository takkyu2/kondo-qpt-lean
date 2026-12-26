module

public import Kondo.ShieldSeam
public import Kondo.ShieldRim

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Growth

open Kondo.Flow Pulse

variable {V : Type} [Fintype V] {o : V → ℕ} {J K : V → V → ℝ}
  {i j : V} {g u a : ℝ} {n : ℕ} {S R : Finset V} {X : Op V}

open Mirror
variable {η f b c : V → ℝ} {t ε : ℝ}

theorem smooth {m h : ℕ} (hn : n+3 = 4*m+6+h) (hh : h ≤ 3)
    {o : Honey n → ℕ} {f : Honey n → ℝ} (p : Mild o (honeyJ n) g u a)
    (ht : 0 < t) (hf : calm f) :
    ∃ z, calm z ∧ price o (honeyJ n) honeyColor g u a z ≤
      price o (honeyJ n) honeyColor g u a f + t*(3*Fintype.card (Honey n)) ∧
      t*edges (honeyJ n) z ≤ 3*(t+2*priceCost a)*(96*((n:ℝ)+3)) := by
  let J := honeyJ n
  obtain ⟨z,hz,hm⟩ := exists_min_image (options f)
    (fun z => price o J honeyColor g u a z + t*edges J z) ⟨f,initial f⟩
  have hz' := hf.inherit hz
  refine ⟨z,hz',?_,?_⟩
  · have hi : 0 ≤ edges J z := sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _
    have h := mul_le_mul_of_nonneg_left ((honey_repair hn hh).bound f hf.small) ht.le
    unfold J at *
    linarith only [hm f (initial f),mul_nonneg ht.le hi,h]
  obtain ⟨d,hd⟩ := side_balance z
  have q := strip_mild hn d p
  have hp := honey_bip n
  have hq := strip_bip hn d 1
  have hs : sparse (honeyJ n) := fun i => (honey_sq i).le
  have hk := strip_sq hn d
  obtain ⟨y,hy,hy',he,hflat⟩ := flatten_price q hq hk (strip_symm hn d 0) ht hz'
  have hyf : y ∈ options f := by
    refine available.mpr fun i => ?_
    obtain ⟨k,_,hk'⟩ := mem_image.mp (available.mp hy i)
    rw [← hk']
    exact available.mp hz k
  obtain ⟨B,hB,hb⟩ := bad_rows hn d hh
  have hc := price_seam q p hq hp hk hs hz' B hb
  have hc' := price_seam p q hp hq hs hk hy' B (fun i hi j => (hb i hi j).symm)
  have hr := mul_le_mul_of_nonneg_left hB (by unfold priceCost; positivity : 0 ≤ priceCost a)
  have hw := mul_le_mul_of_nonneg_left (total_flat hn d hh y hy'.small hflat) ht.le
  have hv := mul_le_mul_of_nonneg_left
    ((mul_le_mul_of_nonneg_left (side_sum hn d z) (by norm_num : (0:ℝ) ≤ 3)).trans hd) ht.le
  unfold J at hm
  linarith only [hm y hyf,he,hc,hc',hr,hw,hv]

end Growth

end Kondo
