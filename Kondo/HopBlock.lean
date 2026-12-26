module

public import Kondo.BridgeCAR
public import Kondo.Seam

@[expose] public section

noncomputable section

open Classical Matrix Finset
open scoped Matrix

namespace Kondo

namespace Clifford

open Mirror

variable {V W : Type} [Fintype V] [Fintype W] {l r : W → V}
  (h : Function.Bijective (Sum.elim l r))

variable {t : W → ℝ} (ht : ∀ i, t i*t i = 1)

variable {J : V → V → ℝ} {η : V → ℝ} {σ : W → ℝ}

omit [Fintype V] [Fintype W] in
theorem mirror_sign (hw : Wall J η l r σ) (hp : bipartite J η) (i : W) :
    (η (l i)*σ i)*(η (l i)*σ i) = 1 := by
  rw [mul_mul_mul_comm,hp.1,hw.sign,one_mul]

omit [Fintype V] [Fintype W] in
theorem hop_sign (hw : Wall J η l r σ) (hp : bipartite J η) (i j : W) :
    J (r i) (r j) * ((η (l i)*σ i)*(η (l j)*σ j)) = -J (l i) (l j) := by
  by_cases h0 : J (l i) (l j) = 0
  · rw [hw.inside,h0,zero_mul,zero_mul,neg_zero]
  rw [hw.inside,hp.2 _ _ h0,mul_mul_mul_comm (-η (l j)) (σ i),
    mul_mul_mul_comm _ (σ i*σ j) _ (σ i*σ j),mul_mul_mul_comm (σ i) (σ j),
    hw.sign,hw.sign,one_mul,mul_one,neg_mul,hp.1,mul_neg,mul_one]

omit [Fintype V] [Fintype W] in
theorem no_loop (hp : bipartite J η) (i : V) : J i i = 0 := by
  by_contra hc
  have he := hp.2 i i hc
  have hz : η i = 0 := by linarith
  simpa [hz] using hp.1 i

include h in
theorem sides {A : Type} [AddCommMonoid A] (f : V → A) :
    ∑ x, f x = ∑ i, f (l i) + ∑ i, f (r i) := by
  rw [← Equiv.sum_comp (Equiv.ofBijective _ h) f,Fintype.sum_sum_type]
  rfl

theorem partition {A : Type} [AddCommMonoid A] [Module ℝ A]
    (hj : ∀ i j, J i j = J j i) (hw : Wall J η l r σ) (f : V → V → A) :
    (∑ i, ∑ j, J i j • f i j) =
      (∑ i, ∑ j, J (l i) (l j) • f (l i) (l j)) +
      (∑ i, ∑ j, J (r i) (r j) • f (r i) (r j)) +
      ∑ i, J (l i) (r i) • (f (l i) (r i) + f (r i) (l i)) := by
  have hl (i : W) : (∑ j, J (l i) (r j) • f (l i) (r j)) =
      J (l i) (r i) • f (l i) (r i) := by
    rw [sum_eq_single_of_mem i (mem_univ _)]
    exact fun j _ h => by rw [hw.match' i j h.symm,zero_smul]
  have hr (i : W) : (∑ j, J (r i) (l j) • f (r i) (l j)) =
      J (l i) (r i) • f (r i) (l i) := by
    rw [sum_eq_single_of_mem i (mem_univ _),hj]
    exact fun j _ h => by rw [hj,hw.match' j i h,zero_smul]
  rw [sides hw.sides]
  simp_rw [show ∀ x, (∑ j, J x j • f x j) = _ from fun x =>
    sides hw.sides (fun j => J x j • f x j)]
  simp only [hl,hr,smul_add,sum_add_distrib]
  ac_rfl

end Clifford

end Kondo
