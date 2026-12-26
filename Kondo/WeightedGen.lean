module

public import Kondo.Internal

@[expose] public section

noncomputable section

open Classical Matrix Finset

namespace Kondo

variable {V : Type} [Fintype V] {X : Atom} {o : V → ℕ} {C : Table V}
  {B : Op V} {η : V → ℝ} {J : V → V → ℝ}

def weighted (η : V → ℝ) (X : Atom) := ∑ i, η i • atSite i X

theorem weighted_one (X : Atom) : weighted (1:V → ℝ) X = total V X := by simp [weighted,total]

theorem weighted_trans (η : V → ℝ) (X : Atom) :
    (weighted η X)ᵀ = weighted η Xᵀ := by simp [weighted,transpose_sum]

theorem weighted_local (η : V → ℝ) (X Y : Atom) (i : V) :
    comm (weighted η X) (atSite i Y) = η i • atSite i (comm X Y) := by
  rw [weighted,comm_sum,sum_eq_single i]
  · rw [comm_smul,comm,comm,lift_sub,lift_mul,lift_mul]
  · intro j _ hj
    rw [comm_smul,comm_eq.mpr (disjoint_sites hj _ _),smul_zero]
  · simp

theorem weighted_ann (h : Generator X) (η : V → ℝ) :
    weighted η X * block 0 = 0 := by
  simp only [weighted,Finset.sum_mul,smul_mul_assoc,h.site_kill,smul_zero,sum_const_zero]

theorem weighted_block (h : Generator X) (η : V → ℝ) (I : Pattern V) :
    weighted η X * block I = block I * weighted η X := by
  rw [weighted,Finset.sum_mul,Finset.mul_sum]
  apply sum_congr rfl
  intro i _
  rw [smul_mul_assoc,mul_smul_comm]
  exact congrArg (η i • ·) (tensor_comm _ (h.part_comm (I i)))

theorem weighted_piece (ho : Function.Injective o) (h : Generator X)
    (hc : Commute (weighted η X) B) (I : Pattern V) :
    Commute (weighted η X) (piece o I B) := by
  have hp : Pure o I (comm (weighted η X) (piece o I B)) := by
    rw [weighted,comm_sum]
    refine Pure.sum _ _ fun i _ => ?_
    rw [comm_smul]
    exact ((piece_pure o ho I B).gen_comm ho h i).smul _
  apply comm_eq.mp
  apply Pure.unique ho hp (Pure.zero o I)
  rw [comm,sub_mul,mul_assoc,piece_column,mul_assoc _ (weighted η X),weighted_ann h,mul_zero,
    ← mul_assoc,← mul_assoc,weighted_block h,mul_assoc (block I) _ B,hc.eq,mul_assoc,mul_assoc,
    weighted_ann h,mul_zero,mul_zero,sub_zero,zero_mul]

theorem kt_weighted (ho : Function.Injective o) (h : Generator X)
    (hi : Commute (totalC C) (weighted η X)) (hk : Commute (weighted η X) (kinetic o J))
    (g u : ℝ) : Commute (totalC (kt o J g u C)) (weighted η X) := by
  have hd := dress_algebra _ hi hk
  change _ * _ = _ * _
  rw [totalC, Finset.sum_mul, Finset.mul_sum]
  apply sum_congr rfl
  intro I _
  unfold kt drive
  split
  · simp
  · exact ((weighted_piece ho h hd I).symm.smul_left _).eq

theorem weighted_odd (η : V → ℝ) (h : EvenLocal X) (o : V → ℕ) (i : V) (Y : Atom) :
    comm (weighted η X) (jw o i * atSite i Y) =
      η i • (jw o i * atSite i (comm X Y)) := by
  have ht : comm (weighted η X) (jw o i) = 0 := by
    rw [weighted,comm_sum]
    exact sum_eq_zero fun j _ => by
      rw [comm_smul,comm_eq.mpr (jw_even o i j h).symm,smul_zero]
  rw [comm_right,ht,zero_mul,zero_add,weighted_local,mul_smul_comm]

end Kondo
