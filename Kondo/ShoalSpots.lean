module

public import Kondo.ShoalShift

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Shoal

open Real DOS Readout Diffusion Trinomial

variable {V : Type} [Fintype V] {K U : V → V → ℝ} {T B : Matrix V V ℝ}
  {e τ f η : V → ℝ} {ω : Op V →ₗ[ℝ] ℝ} {b c a h d D C L' : ℝ}
  {L n m : ℕ}

open Reverse Reef Axis

theorem count_pos (hd : Size L d) : 0 < Infra.count (freeK (honeyJ L) d) :=
  lt_of_lt_of_le (by norm_num : (0:ℝ)<0.13278) (Radial.parameters hd).2.2.2.2.2.1

theorem no_origin (hd : Size L d) {s : Spot} (hs : s ∈ sameSide) :
    site (L+3) s ≠ 0 := by
  have hn : 6 < L+3 := by have := hd.box; omega
  have ht : ∀ t ∈ sameSide, t.2 ≠ (0,0) := by decide +kernel
  have hh := same_data.2 _ hs
  intro he
  have hv (i : ℤ) (hi : i.natAbs ≤ 3) (h : (i:ZMod (L+3)) = 0) : i=0 :=
    short_unique hn hi (by decide) (by rw [h,Int.cast_zero])
  exact ht _ hs (Prod.ext (hv _ hh.1 (congrArg Prod.fst he)) (hv _ hh.2 (congrArg Prod.snd he)))

theorem subtotal (hd : Size L d) {l : List Spot} (hl : (l.map Prod.snd).Nodup)
    (hs : ∀ x ∈ l, small x.2) {p : Bool} (n : ℕ)
    (hk : ∀ x ∈ l, unitFee L d * x.1 ≤
      links (freeK (honeyJ L) d) (true,0) (p,site (L+3) x)) :
    (l.map fun s => ((s.1:ℝ)/10000)^n).sum ≤
      ∑ t : Point L, walkK L d (true,0) (p,t) ^ n := by
  have hn := distinct (N := L+3) (by have := hd.box; omega) hl hs
  refine le_trans ?_ (Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.subset_univ (l.map (site (L+3))).toFinset) (fun t _ _ =>
    pow_nonneg (pos (Radial.parameters hd).1.nn (count_pos hd) _ _) n))
  rw [List.sum_toFinset _ hn,List.map_map]
  apply List.sum_le_sum
  intro s h
  apply pow_le_pow_left₀ (by positivity)
  apply (le_div_iff₀ (count_pos hd)).mpr
  have hu := hk _ h
  unfold unitFee at hu
  linarith only [hu]

end Shoal

end Kondo
