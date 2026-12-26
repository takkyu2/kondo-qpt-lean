module

public import Kondo.ArrowCost
public import Kondo.ArrowSmall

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

open Clifford
variable (hw : Wall J η l r σ) (hj : ∀ i j, J i j = J j i)

def bridge (J : V → V → ℝ) (l r : W → V) (σ : W → ℝ) (f : V × V → ℝ) (i : W) :=
  σ i * J (l i) (r i) * f (l i,r i)

omit [Fintype V] in
include hw in
theorem bridge_sq (f : V × V → ℝ) :
    (∑ i, (bridge J l r σ f i)^2) = crossing J l r f := by
  refine sum_congr rfl fun i _ => ?_
  rw [sum_eq_single_of_mem i (mem_univ _)]
  · rw [bridge,mul_assoc,mul_pow,pow_two (σ i),hw.sign,one_mul]
  exact fun j _ h => by simp [hw.match' i j h.symm]

include hw hj in
theorem right_sum (f : V × V → ℝ) (i : W) :
    source J η f (r i) = -η (l i) * ((∑ j, J (l i) (l j)^2 * f (r i,r j)) +
      J (l i) (r i)^2 * f (r i,l i)) := by
  rw [source,split_sum hw.sides,hw.color,add_comm]
  simp_rw [inner_sq hw]
  congr 2
  rw [sum_eq_single_of_mem i (mem_univ _),hj (r i)]
  exact fun j _ h => by simp [hj (r i),hw.match' j i h]

include hw in
theorem left_sum (f : V × V → ℝ) (i : W) :
    source J η f (l i) = η (l i) * ((∑ j, J (l i) (l j)^2 * f (l i,l j)) +
      J (l i) (r i)^2 * f (l i,r i)) := by
  rw [source,split_sum hw.sides]
  congr 2
  rw [sum_eq_single_of_mem i (mem_univ _)]
  exact fun j _ h => by simp [hw.match' i j h.symm]

include hw hj in
theorem cuts (hf : Skew f) :
    let v := source J η f
    let b := source J η (copy hw.sides l f)
    let c := source J η (copy hw.sides r f)
    let k := bridge J l r σ f
    (∀ i, v (l i) = b (l i) + k i * wallJ J η l r σ i) ∧
    (∀ i, v (r i) = c (r i) + k i * wallJ J η l r σ i) ∧
    (∀ i, b (r i) = -b (l i)) ∧ (∀ i, c (l i) = -c (r i)) := by
  have he (i : W) : bridge J l r σ f i * wallJ J η l r σ i =
      η (l i) * (J (l i) (r i)^2 * f (l i,r i)) := by
    unfold bridge wallJ
    linear_combination (η (l i) * J (l i) (r i)^2 * f (l i,r i)) * hw.sign i
  refine ⟨?_,?_,?_,?_⟩ <;> intro i <;>
    simp only [left_sum hw,right_sum hw hj,he,copy,glue_left,glue_right,Pi.zero_apply,
      hf (r i) (l i)] <;> ring

end Arrows

end Kondo
