module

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

variable {m n h : ℕ} (hn : n+3 = 4*m+6+h) (d : Axis)

theorem honey_row (p : Honey n × Honey n → ℝ) (x : Honey n) :
    row (honeyJ n) p x = ∑ k, (p (x,honeyStep x k))^2 := by
  simpa [honeyJ] using bond_row honeyStep (fun _ _ => 1) x (honey_inj x) p

def slant (a : Axis) (p : Honey n × Honey n → ℝ) (x : Honey n) :=
  ∑ k : Axis, if k = a then 0 else (p (x,honeyStep x k))^2

theorem balance (p : Honey n × Honey n → ℝ) :
    ∃ a : Axis, 3*(∑ x, slant a p x) ≤ 2*cost (honeyJ n) p := by
  have he (x : Honey n) : (∑ a, slant a p x) = 2*row (honeyJ n) p x := by
    rw [honey_row]
    simp [slant,Fin.sum_univ_three]
    ring
  obtain ⟨a,_,ha⟩ := exists_min_image (univ : Finset Axis) (fun a => ∑ x, slant a p x)
    univ_nonempty
  use a
  have hh := sum_le_sum ha
  rw [sum_const,card_univ,nsmul_eq_mul,sum_comm] at hh
  simp only [he,← Finset.mul_sum,Fintype.card_fin,Nat.cast_ofNat] at hh
  exact hh

theorem net_row (x : Panel m n) (u : ℝ) (p : Honey n × Honey n → ℝ) :
    row (stripK hn d u) p (chart hn d (.inl x)) =
      ∑ k, (Mirror.link 0 u x k * p (chart hn d (.inl x),chart hn d (.inl (visit x k))))^2 := by
  unfold row
  rw [← Equiv.sum_comp (chart hn d),Fintype.sum_sum_type]
  simp only [stripK,extendK,Equiv.symm_apply_apply,idle,Sum.elim_inl,Sum.elim_inr,
    zero_mul,zero_pow (by decide : (2:ℕ) ≠ 0),sum_const_zero,add_zero]
  exact bond_row visit (Mirror.link 0 u) x (visit_inj x)
    (fun y => p (chart hn d (.inl y.1),chart hn d (.inl y.2)))

theorem rest (p : Honey n × Honey n → ℝ) :
    cost (stripK hn d 0) p ≤ ∑ i, slant d p i := by
  refine sum_le_sum fun i _ => ?_
  obtain ⟨z,rfl⟩ := (chart hn d).surjective i
  cases z with
  | inr w =>
    rw [show row (stripK hn d 0) p (chart hn d (.inr w)) = 0 by simp [row,zero_row]]
    exact sum_nonneg fun _ _ => by split <;> positivity
  | inl x =>
    rw [net_row,slant,← Equiv.sum_comp (orient d x)
      (fun k => if k = d then (0:ℝ) else
        p (chart hn d (.inl x),honeyStep (chart hn d (.inl x)) k)^2)]
    refine le_of_eq (sum_congr rfl fun k _ => ?_)
    by_cases hk : k = 0
    · simp [Mirror.link,hk,orient_zero]
    have hd : orient d x k ≠ d :=
      fun h => hk ((orient d x).injective (h.trans (orient_zero d x).symm))
    simp [Mirror.link,hk,hd,bond_chart hn d k (x := x) (Or.inl hk)]

end Arrows

end Kondo
