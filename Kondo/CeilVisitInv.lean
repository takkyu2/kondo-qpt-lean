module

public import Kondo.CeilInverse

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Gas

open Kondo.Flow

variable {X V : Type} [Fintype X] [Fintype V] {π : X → V} {H K : Matrix X X ℝ}
   {D : Matrix V V ℝ} {j h δ β r : ℝ}

theorem matrix_charge {P : Matrix V V ℝ} (hn : ∀ i j, 0 ≤ P i j)
    (hr : ∀ i, ∑ j, P i j ≤ 1/32) :
    ∃ D : Matrix V V ℝ, (∀ i j, 0 ≤ D i j) ∧ (∀ i, 1 ≤ D i i) ∧
    (∀ i, ∑ j, D i j ≤ 2) ∧ (∀ i j, ∑ z, P i z * D z j ≤ D i j / 16) := by
  let A := (16:ℝ) • P
  have ha : ∀ i j, 0 ≤ A i j := fun i j => mul_nonneg (by norm_num) (hn i j)
  have hb (i : V) : ∑ j, A i j ≤ 1/2 := by
    simp only [A,Matrix.smul_apply,smul_eq_mul,← Finset.mul_sum]
    linarith only [hr i]
  let U := (1-A)⁻¹
  have he (i j : V) : U i j = (if i = j then 1 else 0) +
      16*(∑ z, P i z * U z j) := by
    have eq := congrArg (fun M : Matrix V V ℝ => M i j) (min_law ha hb)
    simpa only [U,A,smul_mul_assoc,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul,
      Matrix.mul_apply,Matrix.one_apply] using eq
  have hv : ∀ i j, 0 ≤ U i j := min_pos ha hb
  refine ⟨U,hv,fun i => ?_,min_row ha hb,fun i j => ?_⟩
  · rw [he,ite_eq_left rfl]
    exact le_add_of_nonneg_right (mul_nonneg (by norm_num)
      (sum_nonneg fun z _ => mul_nonneg (hn i z) (hv z i)))
  · have h := he i j
    split at h <;> linarith only [h]

theorem charge_cost {P : Matrix V V ℝ} (hr : ∀ i, ∑ j, P i j ≤ 1/32)
    (hc : ∀ i j, ∑ z, P i z * D z j ≤ D i j / 16) (hd : 0 ≤ δ)
    (B : Finset V) (i : V) :
    (∑ z, P i z * (δ + ∑ l ∈ B, D z l)) ≤ (δ + ∑ l ∈ B, D i l) / 16 := by
  simp only [mul_add,Finset.mul_sum,sum_add_distrib,← Finset.sum_mul]
  rw [sum_comm (s := univ) (t := B),add_div]
  have h₁ : (∑ z, P i z)*δ ≤ δ / 16 := by
    linarith only [hd,mul_le_mul_of_nonneg_right (hr i) hd]
  rw [Finset.sum_div]
  exact add_le_add h₁ (sum_le_sum fun l _ => hc i l)

end Gas

end Kondo
