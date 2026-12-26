module

public import Kondo.ReadMode

@[expose] public section

noncomputable section

open Classical Matrix Finset
open scoped Matrix

namespace Kondo

namespace Readout

variable {V : Type} [Fintype V] {J K U : V → V → ℝ} {η f g v w e : V → ℝ}
  {ω : Op V →ₗ[ℝ] ℝ}

theorem exists_eigen (hk : ∀ i j, K i j = K j i) : ∃ U e, Eigen K U e := by
  let A := diagonal (fun i => ∑ j, K i j) - Matrix.of K
  have ha : Aᵀ = A := by
    unfold A
    rw [transpose_sub,diagonal_transpose]
    congr 1
    ext i j
    exact hk j i
  obtain ⟨E⟩ := Levels.exists_of_symm ha
  refine ⟨fun k i => E.U i k,E.e,?_,?_,?_⟩
  · intro k l
    rw [← Matrix.one_apply,← E.left]
    rfl
  · intro i j
    rw [← Matrix.one_apply,← E.right]
    rfl
  intro k i
  have h := congrArg (fun X : Matrix V V ℝ => X i k) E.eigen
  dsimp only [A] at h
  rw [sub_mul,Matrix.sub_apply,Matrix.diagonal_mul,Matrix.mul_diagonal,mul_comm (E.U i k)] at h
  simp only [mul_sub,sum_sub_distrib,← Finset.sum_mul]
  exact h

theorem Eigen.form (h : Eigen K U e) (k : V) :
    ∑ i, ∑ j, K i j * (U k i-U k j) * U k i = e k := by
  simp only [← Finset.sum_mul,h.2.2]
  simp_rw [mul_assoc]
  rw [← Finset.mul_sum,h.1,ite_eq_left rfl,mul_one]

theorem Eigen.energy (h : Eigen K U e) (hk : ∀ i j, K i j = K j i) (k : V) :
    ∑ i, ∑ j, K i j * (U k i-U k j)^2 = 2*e k := by
  have hh := h.form k
  conv_lhs at hh => rw [sum_comm]
  rw [two_mul]
  conv_rhs => lhs; rw [← hh]
  conv_rhs => rhs; rw [← h.form k]
  rw [← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [← sum_add_distrib]
  refine sum_congr rfl fun j _ => ?_
  rw [hk j i]
  ring

theorem Eigen.pos (h : Eigen K U e) (hk : ∀ i j, K i j = K j i)
    (hn : ∀ i j, 0 ≤ K i j) (k : V) : 0 ≤ e k := by
  have ht : 0 ≤ ∑ i, ∑ j, K i j * (U k i-U k j)^2 :=
    sum_nonneg fun i _ => sum_nonneg fun j _ => mul_nonneg (hn i j) (sq_nonneg _)
  linarith only [ht,h.energy hk k]

end Readout

end Kondo
