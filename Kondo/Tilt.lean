module

public import Kondo.Slant
public import Kondo.BondsField

@[expose] public section

noncomputable section

open Classical Matrix Finset

namespace Kondo

namespace Mirror

variable {m n h : ℕ} {r : Period m} {x y : Panel m n}

variable (hn : n+3 = 4*m+6+h) (a : Axis)

def orient (a : Axis) (x : Panel m n) := (slot x.2.1).trans (Equiv.swap 0 a)

theorem orient_zero (x : Panel m n) : orient a x 0 = a := by simp [orient,slot_zero]

theorem bond_chart {x : Panel m n} (d : Axis) (hd : d ≠ 0 ∨ topRow x ≠ 0) :
    chart hn a (.inl (visit x d)) = honeyStep (chart hn a (.inl x)) (orient a x d) := by
  change steerHoney a (place (visit x d)) =
    honeyStep (steerHoney a (place x)) (Equiv.swap 0 a (slot x.2.1 d))
  rw [steer_step]
  rcases hd with hd|ht
  · rw [slant_step x d hd]
  rw [regular_step x ht d]

theorem net_row (x : Panel m n) (u : ℝ) (p : Honey n → ℝ) :
    rowEnergy (stripK hn a u) p (chart hn a (.inl x)) =
      ∑ d, (link 0 u x d * (p (chart hn a (.inl x))-p (chart hn a (.inl (visit x d)))))^2 := by
  unfold rowEnergy
  rw [← Equiv.sum_comp (chart hn a),Fintype.sum_sum_type]
  simp only [stripK,extendK,Equiv.symm_apply_apply,idle,Sum.elim_inl,Sum.elim_inr,
    zero_mul,zero_pow (by decide : (2:ℕ) ≠ 0),sum_const_zero,add_zero]
  exact bond_row visit (link 0 u) x (visit_inj x) (fun y => p (chart hn a (.inl y)))

theorem zero_row (x : Bool × Fringe h n) (u : ℝ) (y : Honey n) :
    stripK hn a u (chart hn a (.inr x)) y = 0 := by simp [stripK,extendK,idle]

theorem side_exact (x : Panel m n) (p : Honey n → ℝ) :
    rowEnergy (stripK hn a 0) p (chart hn a (.inl x)) = sideRow a p (chart hn a (.inl x)) := by
  rw [net_row,sideRow,← Equiv.sum_comp (orient a x)
    (fun d => if d = a then (0:ℝ) else (p (chart hn a (.inl x)) -
      p (honeyStep (chart hn a (.inl x)) d))^2)]
  refine sum_congr rfl fun d _ => ?_
  by_cases hd : d = 0
  · simp [link,hd,orient_zero]
  have hn' : orient a x d ≠ a := by
    exact fun h => hd ((orient a x).injective (h.trans (orient_zero a x).symm))
  simp [link,hd,hn',bond_chart hn a d (x := x) (Or.inl hd)]

end Mirror

end Kondo
