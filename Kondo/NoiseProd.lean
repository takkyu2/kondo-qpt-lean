module

public import Kondo.WickFinite

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Noise

open Kondo.Flow

open Kondo.Wick

variable {I J D V : Type} {C : I → I → ℝ} {G H : List I → ℝ}
  {p : J → I} {a : J → ℝ} {K : J → J → ℝ} {W : List J}
  {r s b m t : ℝ}

def weight (w : J → ℝ) (A : List J) : ℝ := (A.map w).prod

@[simp] theorem weight_nil (w : J → ℝ) : weight w [] = 1 := rfl
@[simp] theorem weight_cons (w : J → ℝ) (i : J) (A : List J) :
    weight w (i::A) = w i * weight w A := rfl

theorem weight_nonneg {w : J → ℝ} (h : ∀ i, 0 ≤ w i) (A : List J) : 0 ≤ weight w A := by
  induction A with
  | nil => exact zero_le_one
  | cons i A ih => exact mul_nonneg (h i) ih

theorem weight_const (b : ℝ) (A : List J) : weight (fun _ => b) A = b^A.length := by
  induction A with
  | nil => simp
  | cons i A ih => rw [weight_cons,ih,List.length_cons,pow_succ']

theorem weight_le {v w : J → ℝ} (A : List J) (h : ∀ i ∈ A, 0 ≤ v i ∧ v i ≤ w i) :
    weight v A ≤ weight w A := by
  induction A with
  | nil => exact le_rfl
  | cons i A ih =>
    simp only [List.forall_mem_cons] at h
    exact mul_le_mul h.1.2 (ih h.2)
      (List.prod_nonneg (by simpa [List.forall_mem_map] using fun j hj => (h.2 j hj).1))
      (h.1.1.trans h.1.2)

end Noise

end Kondo
