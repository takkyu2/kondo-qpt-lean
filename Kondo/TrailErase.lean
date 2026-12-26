module

public import Kondo.TrailDilute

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

open Polymer
variable {f k : V → ℝ}

def keep (B : Finset V) : Finset (Point V) :=
  univ.filter fun x => Disjoint B (region x.1.1 x.2)

theorem loss (m : Mild o J g u a) (hf : faint f) (B : Finset V) :
    (∑ x ∈ univ \ keep B, rate J a f x) ≤ (1/25:ℝ) * B.card := by
  let t := fun x : Point V => ∑ j ∈ B, if j ∈ (system m).zone x then rate J a f x else 0
  have hn (x : Point V) (j : V) : 0 ≤ if j ∈ (system m).zone x then rate J a f x else 0 := by
    split
    · exact rate_nn _ m.pos.le _ _
    · exact le_rfl
  calc
    _ ≤ ∑ x ∈ univ \ keep B, t x := by
      refine sum_le_sum fun x hx => ?_
      have he : ¬ Disjoint B ((system m).zone x) := fun h =>
        (mem_sdiff.mp hx).2 (mem_filter.mpr ⟨mem_univ _,h⟩)
      obtain ⟨j,hj,hx⟩ := not_disjoint_iff.mp he
      simpa [hx,t] using single_le_sum (f := fun i =>
        if i ∈ (system m).zone x then rate J a f x else 0) (fun i _ => hn x i) hj
    _ ≤ ∑ x, t x := sum_le_sum_of_subset_of_nonneg (subset_univ _)
      (fun x _ _ => sum_nonneg fun j _ => hn x j)
    _ ≤ _ := by
      unfold t
      rw [sum_comm]
      have h := sum_le_sum (s := B) (fun j _ => classified m hf j)
      rwa [sum_const,nsmul_eq_mul,mul_comm] at h

theorem seam_input (m : Mild o J g u a) (m' : Mild o K g u a) {B : Finset V}
    (hb : ∀ i ∉ B, ∀ j ∉ B, J i j = K i j) (he : ∀ i ∉ B, f i = k i)
    (x : Point V) (hx : x ∈ keep B) :
    (system m).path x.1 x.2.1 = (system m').path x.1 x.2.1 ∧
    (system m).path x.1 x.2.2 = (system m').path x.1 x.2.2 ∧
    ((1/4:ℝ) • strengths f) x.1 = ((1/4:ℝ) • strengths k) x.1 := by
  have hs : Disjoint B (region x.1.1 x.2) := (mem_filter.mp hx).2
  obtain ⟨hl,hr⟩ := disjoint_union_right.mp hs
  refine ⟨profile_same _ _ _ _ _ _ (fun i hi j hj => hb i (disjoint_right.mp hl hi)
    j (disjoint_right.mp hl hj)), profile_same _ _ _ _ _ _ (fun i hi j hj =>
      hb i (disjoint_right.mp hr hi) j (disjoint_right.mp hr hj)),?_⟩
  simp only [Pi.smul_apply,strengths,he _ (disjoint_right.mp hl (root_extent _ _))]

end Growth

end Kondo
