module

public import Kondo.CapSum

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

/-- Coefficients integrated over the two opposite half-intervals. -/
def insertion (A : Op V) (o : V → ℕ) (a : ℝ) (i : V) : Op V :=
  ∑' n : ℕ, a^n • term A o i n

theorem cap_scaled (h : LocalCost o A r) (ho : Function.Injective o)
    (ha : 0 ≤ a) (i : V) (n : ℕ) : Cap (a^n • term A o i n) ((a*r)^n) := by
  have hh := (cap_term h ho i n).scale (a^n)
  rw [abs_of_nonneg (by positivity),← mul_pow] at hh
  exact hh

theorem inserted (h : LocalCost o A r) (ho : Function.Injective o) (ha : 0 ≤ a)
    (hr : a*r < 1) (i : V) : HasSum (fun n : ℕ => a^n • term A o i n) (insertion A o a i) :=
  (Cap.summable (cap_scaled h ho ha i) (summable_geometric_of_lt_one
    (mul_nonneg ha h.1) hr)).hasSum

theorem insertion_tr (h : LocalCost o A r) (ho : Function.Injective o) (ha : 0 ≤ a)
    (hr : a*r < 1) (i : V) : (insertion A o a i)ᵀ = insertion A o a i := by
  have hx := inserted h ho ha hr i
  have ht : Continuous (fun X : Op V => Xᵀ) := by fun_prop
  have hh := hx.map (Matrix.transposeAddEquiv (Config V) (Config V) ℝ).toAddMonoidHom ht
  change HasSum (fun n : ℕ => (a^n • term A o i n)ᵀ) _ at hh
  simp only [transpose_smul,term_tr] at hh
  exact hh.unique hx

def remainder (A : Op V) (o : V → ℕ) (a : ℝ) (i : V) :=
  insertion A o a i - (term A o i 0 + a • term A o i 1)

theorem remainder_sum (h : LocalCost o A r) (ho : Function.Injective o) (ha : 0 ≤ a)
    (hr : a*r < 1) (i : V) :
    HasSum (fun n : ℕ => a^(n+2) • term A o i (n+2)) (remainder A o a i) := by
  have ht := (hasSum_nat_add_iff' 2).mpr (inserted h ho ha hr i)
  simpa only [sum_range_succ,sum_range_zero,zero_add,pow_zero,pow_one,one_smul,remainder] using ht

theorem cap_remainder (h : LocalCost o A r) (ho : Function.Injective o) (ha : 0 ≤ a)
    (hr : a*r < 1) (i : V) : Cap (remainder A o a i) ((a*r)^2/(1-a*r)) := by
  refine Cap.series (fun n => cap_scaled h ho ha i (n+2)) (remainder_sum h ho ha hr i) ?_
  simp only [pow_add]
  rw [div_eq_inv_mul]
  exact (hasSum_geometric_of_lt_one (mul_nonneg ha h.1) hr).mul_right _

end Slab

end Kondo
