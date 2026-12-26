module

public import Kondo.SliceCap

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Polymer

open Pulse Kondo.Flow MeasureTheory

variable {T : Type} [DecidableEq T] {o : T → ℕ} {S R : Finset T} {i : T}

def swapSign (o : T → ℕ) (i j : T) : ℝ := if o j < o i then -1 else 1

def lead (o : T → ℕ) (S : Finset T) (i : T) := ∏ j ∈ S, swapSign o i j

def cross (o : T → ℕ) (S R : Finset T) := ∏ i ∈ S, lead o R i

omit [DecidableEq T] in
theorem lead_abs (o : T → ℕ) (S : Finset T) (i : T) : |lead o S i| = 1 := by
  simp [lead,Finset.abs_prod,swapSign,apply_ite abs]

omit [DecidableEq T] in
theorem cross_cancel (o : T → ℕ) (S R : Finset T) : cross o S R * cross o S R = 1 := by
  have h : |cross o S R| = 1 := by simp [cross,Finset.abs_prod,lead_abs]
  rw [← sq,← sq_abs,h,one_pow]

theorem cross_left (h : Disjoint S R) (hi : i ∈ S) :
    lead o (S ∪ R) i * cross o (S.erase i) R = cross o S R * lead o S i := by
  have he : lead o (S ∪ R) i = lead o S i * lead o R i := prod_union h
  rw [he,cross,cross,← prod_erase_mul S _ hi]
  ring

theorem cross_right (ho : Function.Injective o) (h : Disjoint S R) (hi : i ∈ R) :
    lead o (S ∪ R) i * cross o S (R.erase i) * (-1)^S.card = cross o S R * lead o R i := by
  have he : lead o (S ∪ R) i = lead o S i * lead o R i := prod_union h
  have ha (j : T) (hj : j ∈ S) : swapSign o j i = swapSign o i j * (-1) := by
    have hn : o i ≠ o j := ho.ne (by rintro rfl; exact disjoint_left.mp h hj hi)
    unfold swapSign
    split <;> split <;> first | omega | norm_num
  have hb : cross o S R = cross o S (R.erase i) * (lead o S i * (-1)^S.card) := by
    unfold cross lead
    rw [← prod_const (s := S),← prod_mul_distrib,← prod_mul_distrib]
    refine prod_congr rfl fun j hj => ?_
    rw [← ha j hj,prod_erase_mul _ _ hi]
  rw [he,hb]
  ring

end Polymer

end Kondo
