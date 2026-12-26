module

public import Kondo.ShieldMirror
public import Kondo.BondsField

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

open Mirror
variable {η f b c : V → ℝ} {t ε : ℝ}

def priceCost (a : ℝ) := 1 + 3/(4*a^2)

theorem edge_seam (hs : sparse J) (hf : calm f) (B : Finset V)
    (h : ∀ i ∉ B, ∀ j, J i j = K i j) :
    edges J f ≤ edges K f + 3*B.card := by
  have hh (i : V) : rowEnergy J f i ≤ rowEnergy K f i + (if i ∈ B then 3 else 0) := by
    by_cases hi : i ∈ B
    · rw [ite_eq_left hi]
      exact ((row_le hf.small i).trans (hs i)).trans (le_add_of_nonneg_left (row_nn _ _ _))
    simp only [rowEnergy,h i hi,ite_eq_right hi,add_zero,le_refl]
  have hl := sum_le_sum (s := univ) fun i _ => hh i
  rw [sum_add_distrib] at hl
  simpa only [edges,rowEnergy,← sum_filter,filter_mem_eq_inter,univ_inter,
    sum_const,nsmul_eq_mul,mul_comm (B.card:ℝ)] using hl

theorem price_seam (m : Mild o J g u a) (m' : Mild o K g u a)
    (hp : bipartite J η) (hp' : bipartite K η) (hs : sparse J) (hs' : sparse K)
    (hf : calm f) (B : Finset V) (h : ∀ i ∉ B, ∀ j, J i j = K i j) :
    price o J η g u a f ≤ price o K η g u a f + priceCost a * B.card := by
  have he := press_seam m' m (hf.twisted hp' hs') (hf.twisted hp hs) B
    (fun i hi j _ => (h i hi j).symm) (fun i hi => by simp only [twist,h i hi])
  have hw := mul_le_mul_of_nonneg_left (edge_seam hs hf B h) (by positivity : 0 ≤ 1/a^2)
  unfold price priceCost
  linear_combination he + hw/4

end Growth

end Kondo
