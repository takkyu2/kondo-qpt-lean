module

public import Kondo.SeriesProd
public import Kondo.AvgLeg

@[expose] public section

noncomputable section

open Classical Matrix Finset
open scoped Matrix

namespace Kondo

open Kondo.Flow

variable {V : Type} [Fintype V] {o : V → ℕ} {J K : V → V → ℝ} {η : V → ℝ}
  {A B : Op V} {g u a b : ℝ}

open MeasureTheory Filter Topology
open scoped Matrix.Norms.Operator

namespace Slab

variable {r : ℝ} {X : Op V}

def splitPair (A C : Op V) (a : ℝ) : Op V :=
  (halfLine A C (-a))ᵀ * halfLine A C (-a) - halfLine A C a * (halfLine A C a)ᵀ

def slab (A : Op V) (o : V → ℕ) (a : ℝ) (i : V) : Op V :=
  (1/((4:ℕ):ℝ)) • (splitPair A (c o i false) a - splitPair A (c o i true) a)

theorem signed_pair (x : ℝ) (k n : ℕ) (hk : k ≤ n) (Y Z : Op V) :
    x^n • pair n Y Z =
      ((-x)^k • Y)ᵀ * ((-x)^(n-k) • Z) - (x^k • Y) * (x^(n-k) • Z)ᵀ := by
  simp only [pair,transpose_smul,smul_mul_assoc,mul_smul_comm,smul_sub,smul_smul,
    ← pow_add,Nat.sub_add_cancel hk]
  rw [← mul_pow,mul_neg,mul_one]

theorem split_sum (L : Levels A) (h : LocalCost o A r) (ho : Function.Injective o)
    (ha : 0 ≤ a) (hr : a*r < 1) (i : V) (t : Bool) :
    HasSum (fun n : ℕ => ∑ k ∈ range (n+1), a^n • pairAt A o i t n k)
      (splitPair A (c o i t) a) := by
  have hp := leg_sum L h ho (a := a) (by rwa [abs_of_nonneg ha]) i t
  have hn := leg_sum L h ho (a := -a) (by rwa [abs_neg,abs_of_nonneg ha]) i t
  refine ((cauchy_product (tr_sum hn) hn).sub (cauchy_product hp (tr_sum hp))).congr_fun ?_
  intro n
  rw [← sum_sub_distrib]
  exact sum_congr rfl fun k hk => signed_pair a k n (Nat.le_of_lt_succ (mem_range.mp hk)) _ _

theorem slab_eq (L : Levels A) (h : LocalCost o A r) (ho : Function.Injective o)
    (ha : 0 ≤ a) (hr : a*r < 1) (i : V) : slab A o a i = insertion A o a i := by
  rw [slab,Nat.cast_ofNat]
  have hp := split_sum L h ho ha hr i false
  have hn := split_sum L h ho ha hr i true
  apply HasSum.unique _ (inserted h ho ha hr i)
  refine ((hp.sub hn).const_smul (1/4:ℝ)).congr_fun ?_
  intro n
  simp only [term,piece,Finset.smul_sum,smul_sub,Finset.sum_sub_distrib]
  simp only [smul_comm (a^n) (1/4:ℝ)]

end Slab

end Kondo
