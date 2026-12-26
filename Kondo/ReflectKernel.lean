module

public import Kondo.SwapMirror
public import Kondo.LogTail

@[expose] public section

noncomputable section

open Classical Matrix Finset
open scoped Matrix

namespace Kondo

namespace Mirror

variable {V W : Type} [Fintype V] [Fintype W] {l r : W → V}
  (h : Function.Bijective (Sum.elim l r))

variable {J : V → V → ℝ} {η : V → ℝ} {σ : W → ℝ} {d : ℝ}

include h in
theorem reflect (hd : 0 < d) (hj : ∀ i j, J i j = J j i) (hp : bipartite J η)
    (hs : ∀ i, σ i * σ i = 1)
    (hi : ∀ i j, J (r i) (r j) = J (l i) (l j) * (σ i * σ j))
    (hm : ∀ i j, i ≠ j → J (l i) (r j) = 0)
    (hc : ∀ i, 0 ≤ η (l i) * σ i * J (l i) (r i)) :
    RefKernel l r (freeK J d) := by
  refine ⟨DOS.kernel_symmetric hj d,?_,?_⟩
  · intro i j
    have hh := cov_kernel (swapSides h) hj hj (swap_sign h hs)
      (swap_entry h hj hs hi hm) hd (l i) (l j)
    change freeK J d (glue h r l (l i)) (glue h r l (l j)) = _ at hh
    simpa only [glue_left] using hh
  refine mirror_kernel J l r (fun i => η (l i) * σ i) d hd h hj ?_ hm hc ?_
  · intro i j
    by_cases h0 : J (l i) (l j) = 0
    · rw [hi,h0,zero_mul,zero_mul,mul_zero]
    rw [hi,hp.2 (l i) (l j) h0]
    linear_combination -J (l i) (l j) * η (l j) * σ j * hs i
  · intro i
    rw [mul_mul_mul_comm,hp.1,hs,one_mul]

end Mirror

theorem mirror_rkky {V W : Type} [Fintype V] [Fintype W] (J : V → V → ℝ)
    (η f a b : V → ℝ) (d : ℝ) (l r : W → V) (σ : W → ℝ)
    (h : Function.Bijective (Sum.elim l r))
    (hd : 0 < d) (hj : ∀ i j, J i j = J j i) (hp : bipartite J η)
    (hs : ∀ i, σ i * σ i = 1)
    (hi : ∀ i j, J (r i) (r j) = J (l i) (l j) * (σ i * σ j))
    (hm : ∀ i j, i ≠ j → J (l i) (r j) = 0)
    (hc : ∀ i, 0 ≤ η (l i) * σ i * J (l i) (r i))
    (he : ∀ i, η (r i) = -η (l i))
    (ha : ∀ i, a (l i) = f (l i) ∧ a (r i) = f (l i))
    (hb : ∀ i, b (l i) = f (r i) ∧ b (r i) = f (r i)) :
    let K := freeK J d
    (Matrix.of fun i j => K (l i) (r j)).PosSemidef ∧
      minEnergy (bentSpin K η a) + minEnergy (bentSpin K η b) ≤
        2*minEnergy (bentSpin K η f) := by
  have hk := Mirror.reflect h hd hj hp hs hi hm hc
  exact ⟨hk.pos, mirror_energy _ η f a b l r h hk.sym hk.same hk.pos he ha hb⟩

end Kondo
