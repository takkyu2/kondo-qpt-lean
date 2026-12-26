module

public import Kondo.SlabOperator
public import Kondo.OffDirect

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

theorem free_rec (ho : Function.Injective o) (J : V → V → ℝ)
    (n : ℕ) (i : V) (t : Bool) :
    nest (kinetic o J) (n+1) (c o i t) =
      ∑ l, J i l • nest (kinetic o J) n (c o l t) := by
  rw [nest_succ,comm_swap,comm_free ho,neg_neg,map_sum]
  exact sum_congr rfl fun _ _ => map_smul _ _ _

variable {m : ℝ}

theorem free_test (ho : Function.Injective o)
    (hw : ∀ i, ∑ j, |J i j| ≤ z) (hz : 0 ≤ z)
    (F : Op V →ₗ[ℝ] ℝ) (t : Bool) (hm : 0 ≤ m) (hf : ∀ i, |F (c o i t)| ≤ m)
    (i : V) (n : ℕ) :
    |F (nest (kinetic o J) n (c o i t))| ≤ z^n*m := by
  induction n generalizing i with
  | zero => rw [pow_zero,one_mul]; exact hf i
  | succ n ih =>
    rw [free_rec ho,map_sum]
    apply (abs_sum_le_sum_abs _ _).trans
    calc
      _ ≤ ∑ l, |J i l| * (z^n*m) := by
        refine sum_le_sum fun l _ => ?_
        rw [map_smul,smul_eq_mul,abs_mul]
        exact mul_le_mul_of_nonneg_left (ih l) (abs_nonneg _)
      _ ≤ _ := by
        rw [← Finset.sum_mul,pow_succ',mul_assoc]
        exact mul_le_mul_of_nonneg_right (hw i) (by positivity)

theorem free_leg (ho : Function.Injective o)
    (hw : ∀ i, ∑ j, |J i j| ≤ z) (hz : 0 ≤ z)
    (F : Op V →ₗ[ℝ] ℝ) (t : Bool) (hm : 0 ≤ m) (hf : ∀ i, |F (c o i t)| ≤ m)
    (i : V) (n : ℕ) :
    |F (leg (kinetic o J) o i t n)| ≤ weight (z/2) n*m := by
  rw [leg,map_smul,smul_eq_mul,abs_mul,← leg_norm]
  have he : rise (z/2) 1 n = n.factorial * z^n := by
    rw [rise,Nat.one_ascFactorial,mul_div_cancel₀ z (by norm_num : (2:ℝ) ≠ 0)]
  rw [he,mul_assoc,mul_assoc]
  refine mul_le_mul_of_nonneg_left ((free_test ho hw hz F t hm hf i n).trans ?_)
    (abs_nonneg _)
  exact le_mul_of_one_le_left (by positivity) (by exact_mod_cast Nat.factorial_pos n)

end Slab

end Kondo
