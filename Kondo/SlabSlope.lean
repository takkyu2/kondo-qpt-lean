module

public import Kondo.SlabTerms

@[expose] public section

noncomputable section

open Classical Matrix Finset
open scoped Matrix

namespace Kondo

open Kondo.Flow

variable {V : Type} [Fintype V] {o : V → ℕ} {J K : V → V → ℝ} {η : V → ℝ}
  {A B : Op V} {g u a b : ℝ}

namespace Slab

variable {r q z : ℝ} {s n : ℕ} {X : Op V} {S : Finset V}

theorem pair_zero (ho : Function.Injective o) (A : Op V) (i : V) (t : Bool) :
    pairAt A o i t 0 0 = (2:ℝ) • atSite i ((lower t)ᵀ * lower t) - 1 := by
  have he := car_mixed o ho i i t t
  rw [ite_eq_left ⟨rfl,rfl⟩] at he
  simp only [pairAt,pair,Nat.sub_zero,leg_zero,pow_zero,one_smul]
  rw [← sub_eq_of_eq_add (a := (1 : Op V)) he.symm,c_trans,c,left_string,two_smul]
  abel

theorem term_zero (ho : Function.Injective o) (A : Op V) (i : V) :
    term A o i 0 = atSite i elZ := by
  rw [term,sum_range_one,piece,pair_zero ho,pair_zero ho,elZ,lift_smul,lift_sub]
  module

theorem pair_one (ha : Aᵀ = A) (o : V → ℕ) (i : V) (t : Bool) :
    pairAt A o i t 1 0 + pairAt A o i t 1 1 =
      (1/4:ℝ) • (anti (comm A (c o i t)ᵀ) (c o i t) -
        anti (comm A (c o i t)) (c o i t)ᵀ) := by
  simp only [pairAt,pair,Nat.sub_zero,Nat.sub_self,leg_zero,leg_one,pow_one,
    neg_one_smul,transpose_smul,comm_trans,ha,mul_smul_comm,smul_mul_assoc,anti]
  rw [comm_swap (c o i t)ᵀ A]
  simp only [neg_mul,mul_neg]
  module

theorem term_one (ho : Function.Injective o) (hj : ∀ i j, J i j = J j i)
    (g u : ℝ) (i : V) :
    term (H o J g u) o i 1 =
      (g/8) • atSite i locZ - (u/4) • atSite i elZ := by
  rw [← short_time o J g u ho hj i,term,sum_range_succ,sum_range_one,piece,piece,
    ← smul_add,sub_add_sub_comm,pair_one (H_trans _ _ _ _ hj),pair_one (H_trans _ _ _ _ hj)]
  simp only [Fintype.sum_bool,Bool.false_eq_true,↓reduceIte]
  module

end Slab

end Kondo
