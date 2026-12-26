module

public import Kondo.ReflectKernel

@[expose] public section

noncomputable section

open Classical Matrix Finset
open scoped Matrix

namespace Kondo

namespace Mirror

variable {V W : Type} [Fintype V] [Fintype W] {l r : W → V}
  (h : Function.Bijective (Sum.elim l r))

variable {J K : V → V → ℝ} {η f a b : V → ℝ} {σ : W → ℝ} {d : ℝ}

structure Wall (J : V → V → ℝ) (η : V → ℝ) (l r : W → V) (σ : W → ℝ) : Prop where
  sides : Function.Bijective (Sum.elim l r)
  sign : ∀ i, σ i * σ i = 1
  inside : ∀ i j, J (r i) (r j) = J (l i) (l j) * (σ i * σ j)
  match' : ∀ i j, i ≠ j → J (l i) (r j) = 0
  cut : ∀ i, 0 ≤ η (l i) * σ i * J (l i) (r i)
  color : ∀ i, η (r i) = -η (l i)

def edges (J : V → V → ℝ) (f : V → ℝ) := ∑ i, ∑ j, (J i j * (f i - f j))^2

def acrossCost (J : V → V → ℝ) (l r : W → V) (f : V → ℝ) :=
  ∑ i, ∑ j, (J (l i) (r j) * (f (l i) - f (r j)))^2

theorem Wall.edge_sum (hw : Wall J η l r σ) (hj : ∀ i j, J i j = J j i) (f : V → ℝ) :
    edges J f = edges (fun i j => J (l i) (l j)) (f ∘ l) +
      edges (fun i j => J (l i) (l j)) (f ∘ r) + 2*acrossCost J l r f := by
  have hi (i j : W) (x : ℝ) : (J (r i) (r j) * x)^2 = (J (l i) (l j) * x)^2 := by
    rw [hw.inside,mul_pow,mul_pow,mul_pow,pow_two (σ i),pow_two (σ j),hw.sign,hw.sign,
      one_mul,mul_one,mul_pow]
  have hr : (∑ i, ∑ j, (J (r i) (l j) * (f (r i) - f (l j)))^2) =
      acrossCost J l r f := by
    rw [sum_comm]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by
      rw [hj (r j),← neg_sub (f (l i)),mul_neg,neg_sq]
  rw [edges,split_sum hw.sides]
  simp_rw [show ∀ x, (∑ j, (J x j * (f x - f j))^2) = _ from
    fun x => split_sum hw.sides (fun j => (J x j * (f x - f j))^2)]
  simp only [sum_add_distrib,hi,hr,edges,Function.comp_apply]
  unfold acrossCost
  ring

omit [Fintype V] in
theorem Wall.no_cross (hw : Wall J η l r σ)
    (hf : ∀ i, f (l i) = f (r i)) : acrossCost J l r f = 0 := by
  exact sum_eq_zero fun i _ => sum_eq_zero fun j _ => by
    by_cases he : i = j
    · simp [he,hf]
    simp [hw.match' i j he]

omit [Fintype V] in
theorem cross_pos (i : W) (hj : J (l i) (r i) ≠ 0) (hf : f (l i) ≠ f (r i)) :
    0 < acrossCost J l r f :=
  sum_pos' (fun _ _ => sum_nonneg fun _ _ => sq_nonneg _)
    ⟨i,mem_univ i,sum_pos' (fun _ _ => sq_nonneg _)
      ⟨i,mem_univ i,sq_pos_of_ne_zero (mul_ne_zero hj (sub_ne_zero.mpr hf))⟩⟩

end Mirror

end Kondo
