module

public import Kondo.ArrowBase
public import Kondo.ArrowRow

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

variable (hw : Wall J η l r σ) (hj : ∀ i j, J i j = J j i)

def crossing (J : V → V → ℝ) (l r : W → V) (f : V × V → ℝ) :=
  ∑ i, ∑ j, (J (l i) (r j) * f (l i,r j))^2

def side (J : V → V → ℝ) (l p : W → V) (f : V × V → ℝ) :=
  ∑ i, ∑ j, (J (l i) (l j) * f (p i,p j))^2

omit [Fintype V] [Fintype W] in
include hw in
theorem inner_sq (i j : W) : J (r i) (r j)^2 = J (l i) (l j)^2 := by
  rw [hw.inside,mul_pow,mul_pow,pow_two (σ i),pow_two (σ j),hw.sign,hw.sign,
    one_mul,mul_one]

include hw hj in
theorem split (hf : Skew f) :
    cost J f = side J l l f + side J l r f + 2*crossing J l r f := by
  have hr : (∑ i, ∑ j, (J (r i) (l j) * f (r i,l j))^2) =
      crossing J l r f := by
    rw [sum_comm]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by
      rw [hj (r j),hf (r j),mul_neg,neg_sq]
  have hi (i j : W) (x : ℝ) : (J (r i) (r j) * x)^2 = (J (l i) (l j) * x)^2 := by
    rw [mul_pow,inner_sq hw,mul_pow]
  rw [cost,split_sum hw.sides]
  simp only [row]
  simp_rw [show ∀ x, (∑ j, (J x j * f (x,j))^2) = _ from
    fun x => split_sum hw.sides (fun j => (J x j * f (x,j))^2)]
  simp only [sum_add_distrib,hi,hr,side]
  unfold crossing
  ring

include hw hj in
theorem cloned (p : W → V) (hf : Skew f) :
    cost J (copy hw.sides p f) = 2*side J l p f := by
  rw [split hw hj (copy_skew _ _ hf)]
  simp [side,crossing,copy,two_mul]

include hw hj in
theorem cut (hf : Skew f) :
    cost J (copy hw.sides l f) + cost J (copy hw.sides r f) =
      2 * cost J f - 4 * crossing J l r f := by
  rw [cloned hw hj _ hf,cloned hw hj _ hf,split hw hj hf]
  ring

omit [Fintype V] in
theorem cross_nn (J : V → V → ℝ) (l r : W → V) (f : V × V → ℝ) :
    0 ≤ crossing J l r f := sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _

omit [Fintype V] in
theorem cross_pos (i : W) (hj : J (l i) (r i) ≠ 0) (hf : f (l i,r i) ≠ 0) :
    0 < crossing J l r f :=
  sum_pos' (fun _ _ => sum_nonneg fun _ _ => sq_nonneg _)
    ⟨i,mem_univ i,sum_pos' (fun _ _ => sq_nonneg _)
      ⟨i,mem_univ i,sq_pos_of_ne_zero (mul_ne_zero hj hf)⟩⟩

end Arrows

end Kondo
