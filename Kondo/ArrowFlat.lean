module

public import Kondo.ArrowSmall
public import Kondo.ArrowHoney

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

variable {m n h : ℕ} (hn : n+3 = 4*m+6+h) (d : Axis)

theorem same (x : Panel m n) (ht : topRow x ≠ 0) (p : Honey n × Honey n → ℝ)
    (hp : ∀ i j, Tracks (stripK hn d 1) (stripK hn d 0) honeyColor i j → p (i,j) = 0) :
    row (honeyJ n) p (chart hn d (.inl x)) =
      row (stripK hn d 0) p (chart hn d (.inl x)) := by
  have he : row (honeyJ n) p (chart hn d (.inl x)) =
      row (stripK hn d 1) p (chart hn d (.inl x)) := by
    simp only [row,full_row hn d x ht]
  rw [he,net_row,net_row]
  refine sum_congr rfl fun k _ => ?_
  by_cases hk : k = 0
  · subst k; rw [hp _ _ (strip_tracks hn d x),mul_zero,mul_zero]
  simp [Mirror.link,hk]

theorem flat_cost (hh : h ≤ 3) (p : Honey n × Honey n → ℝ) (hf : Small p)
    (hp : ∀ i j, Tracks (stripK hn d 1) (stripK hn d 0) honeyColor i j → p (i,j) = 0) :
    cost (honeyJ n) p ≤ cost (stripK hn d 0) p + 96*((n:ℝ)+3) := by
  have hb := hf.row_le (J := honeyJ n) (fun i => (honey_sq i).le)
  have hr := rim_bound hn d hh (fun i => row (honeyJ n) p i - row (stripK hn d 0) p i)
    (fun i => by linarith only [row_nn (stripK hn d 0) p i,hb i])
    (fun i hi => sub_eq_zero.mpr (same hn d i hi p hp))
  rw [sum_sub_distrib] at hr
  exact sub_le_iff_le_add'.mp hr

end Arrows

end Kondo
