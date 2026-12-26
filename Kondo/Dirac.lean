module

public import Kondo.LegInput

@[expose] public section

noncomputable section

open Classical Matrix Finset

namespace Kondo

variable {V : Type} [Fintype V] {o : V → ℕ} {i j k : V} {I : Pattern V}
  {A B : Op V} {Y Z : Atom} {η : V → ℝ}


def skewHop (o : V → ℕ) (i j : V) (s : Bool) : Op V :=
  place o i true (lower s) * place o j true (lower s)ᵀ -
  place o i true (lower s)ᵀ * place o j true (lower s)

theorem bond_skew (ho : Function.Injective o) (h : i ≠ j) :
    bond o i j = ∑ s : Bool, skewHop o i j s := by
  rw [bond,link,link,← neg_add,← Finset.sum_add_distrib,← Finset.sum_neg_distrib]
  apply sum_congr rfl
  intro s _
  have hc : c o i s * (c o j s)ᵀ = -((c o j s)ᵀ * c o i s) :=
    eq_neg_of_add_eq_zero_left (by simpa [h] using car_mixed o ho i j s s)
  rw [skewHop,← place_trans,← place_trans]
  change _ = c o i s * (c o j s)ᵀ - (c o i s)ᵀ * c o j s
  rw [hc]
  abel

theorem odd_cross (o : V → ℕ) (h : i ≠ j)
    {a d : Atom} (ha : Graded true a) (hd : Graded true d) (b e : Atom) :
    (place o i true a * place o j true b)ᵀ * (place o i true d * place o j true e) =
    atSite i (aᵀ * d) * atSite j (bᵀ * e) := by
  simpa only [lift_one,mul_one] using
    (odd_sandwich o h (b := b) (e := e) ha hd even_id even_id)

theorem skew_cross (o : V → ℕ) (h : i ≠ j) (s t : Bool) :
    (skewHop o i j s)ᵀ * skewHop o i j t =
      atSite i ((lower s)ᵀ * lower t) * atSite j (lower s * (lower t)ᵀ)
    - atSite i ((lower s)ᵀ * (lower t)ᵀ) * atSite j (lower s * lower t)
    - (atSite i (lower s * lower t) * atSite j ((lower s)ᵀ * (lower t)ᵀ)
       - atSite i (lower s * (lower t)ᵀ) * atSite j ((lower s)ᵀ * lower t)) := by
  rw [skewHop,skewHop,transpose_sub,sub_mul,mul_sub,mul_sub,
    odd_cross o h (lower_odd s) (lower_odd t),
    odd_cross o h (lower_odd s) (lower_odd t).transpose,
    odd_cross o h (lower_odd s).transpose (lower_odd t),
    odd_cross o h (lower_odd s).transpose (lower_odd t).transpose,transpose_transpose]

def spinZ : Atom := (lower false)ᵀ * lower false - (lower true)ᵀ * lower true

theorem num_up : (lower false)ᵀ * lower false =
    (1/2 : ℝ) • (1 + charge + spinZ) := by
  rw [spinZ,← charge_number]
  module

theorem num_down : (lower true)ᵀ * lower true =
    (1/2 : ℝ) • (1 + charge - spinZ) := by
  rw [spinZ,← charge_number]
  module

theorem skew_equal (o : V → ℕ) (h : i ≠ j) (s : Bool) :
    (skewHop o i j s)ᵀ * skewHop o i j s =
     atSite i ((lower s)ᵀ * lower s) * (1 - atSite j ((lower s)ᵀ * lower s)) +
     (1 - atSite i ((lower s)ᵀ * lower s)) * atSite j ((lower s)ᵀ * lower s) := by
  have he : lower s * lower s = 0 := by
    ext a b
    exact add_self_eq_zero.mp (congrArg (fun A : Atom => A a b) (local_car s s))
  rw [skew_cross o h,eq_sub_of_add_eq (local_mixed s s),ite_eq_left rfl,he]
  simp [lift_sub]

theorem skew_diag (o : V → ℕ) (h : i ≠ j) :
    (skewHop o i j true)ᵀ * skewHop o i j true +
    (skewHop o i j false)ᵀ * skewHop o i j false =
    1 - atSite i charge * atSite j charge - atSite i spinZ * atSite j spinZ := by
  rw [skew_equal o h,skew_equal o h,num_up,num_down]
  simp only [lift_add,lift_sub,lift_one,lift_smul,mul_add,add_mul,mul_sub,sub_mul,
    mul_one,one_mul,smul_mul_assoc,mul_smul_comm]
  module

theorem skew_off (o : V → ℕ) (h : i ≠ j) :
    (skewHop o i j false)ᵀ * skewHop o i j true =
      atSite i pairUp * atSite j pairUpᵀ + atSite i pairUpᵀ * atSite j pairUp -
      atSite i raiseC * atSite j raiseCᵀ - atSite i raiseCᵀ * atSite j raiseC := by
  have hr : lower false * (lower true)ᵀ = -raiseCᵀ := by
    rw [raiseC,transpose_mul,transpose_transpose]
    exact eq_neg_of_add_eq_zero_left (by simpa using local_mixed false true)
  have hp : lower false * lower true = -pairUpᵀ := by
    rw [pair_formula,transpose_mul,transpose_transpose,transpose_transpose]
    exact eq_neg_of_add_eq_zero_left (local_car _ _)
  rw [skew_cross o h,hr,hp,← pair_formula]
  simp only [lift_neg,mul_neg,neg_mul,raiseC]
  abel

theorem skew_other (o : V → ℕ) (h : i ≠ j) :
    (skewHop o i j true)ᵀ * skewHop o i j false =
    (skewHop o i j false)ᵀ * skewHop o i j true := by
  have he := congrArg Matrix.transpose (skew_off o h)
  simp only [transpose_mul,transpose_sub,transpose_add,transpose_transpose,lift_transpose]
    at he
  rw [he,skew_off o h]
  simp only [disjoint_sites h.symm]
  abel

theorem bond_square (ho : Function.Injective o) (h : i ≠ j) :
    bond o i j * bond o i j =
    1 - atSite i charge * atSite j charge - atSite i spinZ * atSite j spinZ +
    (2:ℝ) • (atSite i pairUp * atSite j pairUpᵀ + atSite i pairUpᵀ * atSite j pairUp -
      atSite i raiseC * atSite j raiseCᵀ - atSite i raiseCᵀ * atSite j raiseC) := by
  conv_lhs => lhs; rw [← bond_trans]
  rw [bond_skew ho h,Fintype.sum_bool,transpose_add,add_mul,mul_add,mul_add,
    skew_other o h,← skew_diag o h,← skew_off o h,two_smul]
  abel

end Kondo
