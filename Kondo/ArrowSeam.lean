module

public import Kondo.ArrowSmall
public import Kondo.ShieldSeam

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

theorem edge_seam (hs : sparse J) (hf : Small f) (B : Finset V)
    (h : ∀ i ∉ B, ∀ j, J i j = K i j) :
    cost J f ≤ cost K f + 3*B.card := by
  have hh (i : V) : row J f i ≤ row K f i + (if i ∈ B then 3 else 0) := by
    by_cases hi : i ∈ B
    · rw [ite_eq_left hi]
      exact (hf.row_le hs i).trans (le_add_of_nonneg_left (row_nn _ _ _))
    simp only [row,h i hi,ite_eq_right hi,add_zero,le_refl]
  have hl := sum_le_sum (s := univ) fun i _ => hh i
  rw [sum_add_distrib] at hl
  simpa only [cost,row,← sum_filter,filter_mem_eq_inter,univ_inter,
    sum_const,nsmul_eq_mul,mul_comm (B.card:ℝ)] using hl

theorem price_seam (m : Mild o J g u a) (m' : Mild o K g u a)
    (hp : bipartite J η) (hp' : bipartite K η) (hs : sparse J) (hs' : sparse K)
    (hf : Small f) (B : Finset V) (h : ∀ i ∉ B, ∀ j, J i j = K i j) :
    debit o J η g u a f ≤ debit o K η g u a f + priceCost a * B.card := by
  have he := press_seam m' m (hf.faint hp' hs') (hf.faint hp hs) B
    (fun i hi j _ => (h i hi j).symm) (fun i hi => by simp only [source,h i hi])
  have hw := mul_le_mul_of_nonneg_left (edge_seam hs hf B h) (by positivity : 0 ≤ 1/a^2)
  unfold debit priceCost
  linear_combination he + hw/4

end Arrows

end Kondo
