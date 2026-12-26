module

public import Kondo.BitScale
public import Kondo.AllCuts

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Pulse

open Clifford Mirror

variable {V W : Type} [Fintype V] [Fintype W] {l r : W → V}
  {J L : V → V → ℝ} {η f b c : V → ℝ} {σ : W → ℝ}

/-- Staggered graph Laplacian of the potential on the selected bonds. -/
def twist (L : V → V → ℝ) (η f : V → ℝ) (i : V) :=
  η i * ∑ j, L i j ^ 2 * (f i - f j)

def bridge (L : V → V → ℝ) (l r : W → V) (σ : W → ℝ) (f : V → ℝ) (i : W) :=
  σ i * L (l i) (r i) * (f (l i) - f (r i))

variable (hw : Wall L η l r σ) (hs : ∀ i j, L i j = L j i)
  (hL : ∀ i j, L i j ≠ 0 → L i j = J i j)

omit [Fintype V] [Fintype W] in
include hw hL in
theorem bridge_eq (f : V → ℝ) (i : W) :
    bridge L l r σ f i * wallJ J η l r σ i =
      η (l i) * (L (l i) (r i) ^ 2 * (f (l i) - f (r i))) := by
  unfold bridge wallJ
  by_cases ht : L (l i) (r i) = 0
  · simp [ht]
  rw [← hL _ _ ht]
  linear_combination (η (l i) * (L (l i) (r i))^2 * (f (l i) - f (r i))) * hw.sign i

include hw hs in
theorem twist_sides (f : V → ℝ) (i : W) :
    twist L η f (l i) = η (l i) * ((∑ j, L (l i) (l j) ^ 2 * (f (l i) - f (l j))) +
      L (l i) (r i) ^ 2 * (f (l i) - f (r i))) ∧
    twist L η f (r i) = -η (l i) * ((∑ j, L (l i) (l j) ^ 2 * (f (r i) - f (r j))) +
      L (l i) (r i) ^ 2 * (f (r i) - f (l i))) := by
  have hi (j : W) : L (r i) (r j) ^ 2 = L (l i) (l j) ^ 2 := by
    rw [hw.inside,mul_pow,mul_pow,pow_two (σ i),pow_two (σ j),hw.sign,hw.sign,one_mul,mul_one]
  constructor
  · rw [twist,sides hw.sides]
    congr 2
    rw [sum_eq_single_of_mem i (mem_univ _)]
    exact fun j _ h => by simp [hw.match' i j h.symm]
  rw [twist,sides hw.sides,hw.color,add_comm]
  simp_rw [hi]
  congr 2
  rw [sum_eq_single_of_mem i (mem_univ _),hs (r i)]
  exact fun j _ h => by simp [hs (r i),hw.match' j i h]

include hw hs hL in
theorem twist_clones (hd : Mirror.duplicate l r f b c) :
    (∀ i, twist L η f (l i) = twist L η b (l i) + bridge L l r σ f i * wallJ J η l r σ i) ∧
    (∀ i, twist L η f (r i) = twist L η c (r i) + bridge L l r σ f i * wallJ J η l r σ i) ∧
    (∀ i, twist L η b (r i) = -twist L η b (l i)) ∧
    (∀ i, twist L η c (l i) = -twist L η c (r i)) := by
  have h := twist_sides hw hs
  refine ⟨?_,?_,?_,?_⟩ <;> intro i <;>
    simp only [(h f i).1,(h f i).2,(h b i).1,(h b i).2,(h c i).1,(h c i).2,
      bridge_eq hw hL,hd.1,hd.2.1,hd.2.2.1,hd.2.2.2] <;> ring

end Pulse

end Kondo
