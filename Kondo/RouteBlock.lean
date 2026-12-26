module

public import Kondo.RouteCoverage

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Routes

open DOS Real
open scoped ComplexConjugate

variable {m n l i j r : ℕ} {s d g q : ℝ}

attribute [local irreducible] atoms table cells

def block (m : ℕ) := atoms.image (fun t => castZ m t.2)

theorem card_atoms : atoms.card = 1024 := by
  rw [atoms,card_sigma]
  simp only [box_card]
  rw [table,List.sum_toFinset _ cells_unique]
  exact tally.1

theorem block_card (hm : 8 ≤ m) : (block m).card = 1024 := by
  rw [block,card_image_of_injOn (fun _ ht _ ht' he => cast_injective hm ht ht' he),card_atoms]

theorem block_zero (hm : 8 ≤ m) : 0 ∉ block m := by
  intro h
  obtain ⟨t,ht,he⟩ := mem_image.mp h
  exact absent hm ht he

theorem block_size (m : ℕ) (x : Cube m) (hx : x ∈ block m) (a : Axis) :
    ∃ z : ℤ, |z| ≤ 8 ∧ (z : Period m) = x a := by
  obtain ⟨t,ht,rfl⟩ := mem_image.mp hx
  exact ⟨t.2 a,(limits ht).1 a,rfl⟩

theorem block_kernel (h : CWalk.Size m d) :
    0.059105652 ≤ ∑ i ∈ block m, Cubic.kernel m d i := by
  have hm : 8 ≤ m := by have := h.box; omega
  have he : ∑ i ∈ block m, prob m i = 1 := by
    rw [block,sum_image (fun _ ht _ ht' he => cast_injective hm ht ht' he)]
    simp only [prob,← Finset.sum_div]
    have ht : ∑ t ∈ atoms, counts m (castZ m t.2) = ∑ t ∈ atoms, (t.1.2:ℝ) :=
      sum_congr rfl fun _ ht => at_site hm ht
    rw [ht,← Nat.cast_sum,volume_weights]
    norm_num
  have ht := sum_le_sum (s := block m) fun i _ => covered h i
  rw [← Finset.mul_sum,he,mul_one] at ht
  exact ht

end Routes

end Kondo
