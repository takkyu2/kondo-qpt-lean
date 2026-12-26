module

public import Kondo.ReefSpots

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Reef

open Real DOS Bloch
open scoped ComplexConjugate

variable {N n m p q : ℕ} [NeZero N] {a b c d u v x y z : ℂ}


open Reverse Axis
variable {L : ℕ} {d : ℝ}

omit [NeZero N] in
theorem short_unique (hN : 6 < N) {a b : ℤ} (ha : a.natAbs ≤ 3) (hb : b.natAbs ≤ 3)
    (he : (a:ZMod N) = b) : a=b := by
  have hh := Int.eq_zero_of_dvd_of_natAbs_lt_natAbs
    ((ZMod.intCast_eq_intCast_iff_dvd_sub a b N).mp he) (by omega)
  omega

omit [NeZero N] in
theorem distinct (hN : 6 < N) {l : List Spot} (hl : (l.map Prod.snd).Nodup)
    (hs : ∀ x ∈ l, small x.2) : (l.map (site N)).Nodup := by
  let f (v : ℤ × ℤ) : Torus N := (v.1,v.2)
  change (l.map (f ∘ Prod.snd)).Nodup
  rw [← List.map_map]
  apply List.Nodup.map_on _ hl
  intro x hx y hy he
  obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hx
  obtain ⟨b,hb,rfl⟩ := List.mem_map.mp hy
  exact Prod.ext (short_unique hN (hs _ ha).1 (hs _ hb).1 (congrArg Prod.fst he))
    (short_unique hN (hs _ ha).2 (hs _ hb).2 (congrArg Prod.snd he))

def sample (l : List Spot) (f : Torus N → ℝ) : ℝ :=
  (l.map fun s => (s.1:ℝ)*f (site N s)).sum

theorem sample_le (hN : 6 < N) {l : List Spot} (hl : (l.map Prod.snd).Nodup)
    (hs : ∀ x ∈ l, small x.2) {K f : Torus N → ℝ}
    (hk : ∀ i, 0 ≤ K i) (hf : ∀ i, 0 ≤ f i)
    (h : ∀ x ∈ l, d * x.1 ≤ K (site N x)) :
    d * sample l f ≤ ∑ i, K i * f i := by
  have hn := distinct hN hl hs
  refine le_trans ?_ (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ
    (l.map (site N)).toFinset) (fun i _ _ => mul_nonneg (hk i) (hf i)))
  rw [List.sum_toFinset _ hn,List.map_map,sample,← List.sum_map_mul_left]
  apply List.sum_le_sum
  intro s hmem
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (h s hmem) (hf _)

end Reef

end Kondo
