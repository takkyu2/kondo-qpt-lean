module

public import Kondo.Pitch
public import Kondo.Ruler

@[expose] public section

noncomputable section

open Classical Matrix Finset

namespace Kondo

namespace Mirror

variable {m n h : ℕ} {r : Period m} {x y : Panel m n}

variable (hn : n+3 = 4*m+6+h) (a : Axis)

theorem total_change (hh : h ≤ 3) :
    diffSq (honeyJ n) (stripK hn a 1) ≤ 96*((n:ℝ)+3) := by
  apply rim_bound hn a hh
  · intro i
    have he := sum_le_sum (s := univ) fun j _ =>
      show (honeyJ n i j-stripK hn a 1 i j)^2 ≤ 2*(honeyJ n i j)^2+2*(stripK hn a 1 i j)^2 by
        nlinarith [sq_nonneg (honeyJ n i j+stripK hn a 1 i j)]
    rw [sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum,honey_sq] at he
    linarith only [he,strip_sq hn a i]
  intro x ht
  simp [full_row hn a x ht]

theorem total_flat (hh : h ≤ 3) (p : Honey n → ℝ) (hf : smallField p)
    (hp : ∀ i j, Tracks (stripK hn a 1) (stripK hn a 0) honeyColor i j → p i = p j) :
    edges (honeyJ n) p ≤ edges (stripK hn a 0) p + 96*((n:ℝ)+3) := by
  have hr := rim_bound hn a hh (fun i =>
    rowEnergy (honeyJ n) p i - rowEnergy (stripK hn a 0) p i)
    (fun i => by linarith only [row_nn (stripK hn a 0) p i,honey_row_bound p hf i])
    (fun i hi => sub_eq_zero.mpr (equal_row hn a i hi p hp))
  rw [sum_sub_distrib] at hr
  exact sub_le_iff_le_add'.mp hr

theorem honey_repair (hn : n+3 = 4*m+6+h) (hh : h ≤ 3) :
    Repairs (honeyJ n) honeyColor (96*((n:ℝ)+3)) := by
  refine ⟨honey_symm,(honey_bip n).1,?_,?_⟩
  · intro p hp
    apply le_trans (sum_le_sum (s := univ) fun i _ => honey_row_bound p hp i)
    simp [mul_comm]
  intro p
  obtain ⟨a,ha⟩ := side_balance p
  refine ⟨_,_,strip_symm hn a 1,strip_bip hn a 1,strip_symm hn a 0,total_change hn a hh,
    ?_,total_flat hn a hh⟩
  exact (mul_le_mul_of_nonneg_left (side_sum hn a p) (by norm_num : (0:ℝ) ≤ 3)).trans ha

end Mirror

end Kondo
