module

public import Kondo.MeshSchur

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Mesh

open Kondo.Flow

variable {I : Type} [Fintype I] [DecidableEq I] {A B : Matrix I I ℝ}
  {a b r : ℝ}

def Rows (A : Matrix I I ℝ) (a : ℝ) := ∀ i, ∑ j, A i j ^ 2 ≤ a

theorem square_bound (h : schur A ≤ a) (hb : ∀ i j, |A i j| ≤ b) (hb' : 0 ≤ b) :
    Rows A (a*b) := by
  intro i
  apply le_trans _ (mul_le_mul_of_nonneg_right ((schur_row A i).trans h) hb')
  rw [Finset.sum_mul]
  exact sum_le_sum fun j _ => by
    rw [← sq_abs,sq]
    exact mul_le_mul_of_nonneg_left (hb _ _) (abs_nonneg _)

theorem square_both (h : schur A ≤ a) (hb : ∀ i j, |A i j| ≤ b)
    (hb' : 0 ≤ b) (hr : a*b ≤ r) : Rows A r ∧ Rows Aᵀ r := by
  have ht : schur Aᵀ ≤ a := by rwa [schur_sym]
  exact ⟨fun i => (square_bound h hb hb' i).trans hr,
    fun i => (square_bound ht (fun x y => hb y x) hb' i).trans hr⟩

theorem entry_mul (h : schur A ≤ a) (hb : ∀ i j, |B i j| ≤ b) (hb' : 0 ≤ b) (i j : I) :
    |(A*B) i j| ≤ a*b := by
  rw [Matrix.mul_apply]
  apply le_trans (Finset.abs_sum_le_sum_abs _ _)
  apply le_trans _ (mul_le_mul_of_nonneg_right ((schur_row A i).trans h) hb')
  rw [Finset.sum_mul]
  exact sum_le_sum fun k _ => by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (hb _ _) (abs_nonneg _)

omit [Fintype I] [DecidableEq I] in
theorem sub_entry (ha : ∀ i j, |A i j| ≤ a) (hb : ∀ i j, |B i j| ≤ b) (i j : I) :
    |(A-B) i j| ≤ a+b :=
  (abs_sub _ _).trans (add_le_add (ha _ _) (hb _ _))

end Mesh

end Kondo
