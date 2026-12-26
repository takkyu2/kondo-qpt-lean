module

public import Kondo.SlabPair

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

theorem cap_term (ha : LocalCost o A r) (ho : Function.Injective o)
    (i : V) (n : ℕ) :
    Cap (term A o i n) (r^n) := by
  rw [← one_mul (r^n)]
  refine term_sum (f := fun t k => pairAt A o i t n k) ?_ zero_le_one ha.1
  intro t k _
  rw [mul_one]
  exact pair_cap _ (cap_leg ha ho _ _ _) (cap_leg ha ho _ _ _)

theorem cap_term_diff (ha : LocalCost o A r) (ht : LocalCost o (A+B) r)
    (hb : LocalCost o B (r*q)) (hq : 0 ≤ q) (ho : Function.Injective o)
    (i : V) (n : ℕ) :
    Cap (term (A+B) o i n - term A o i n) (n*q*r^n) := by
  have he : term (A+B) o i n - term A o i n =
      ∑ k ∈ range (n+1), (1/4:ℝ) • ((pairAt (A+B) o i false n k - pairAt A o i false n k)
        - (pairAt (A+B) o i true n k - pairAt A o i true n k)) := by
    rw [term,term,← sum_sub_distrib]
    refine sum_congr rfl fun k _ => ?_
    rw [piece,piece,← smul_sub]
    congr 1
    abel
  rw [he]
  refine term_sum (f := fun t k => pairAt (A+B) o i t n k - pairAt A o i t n k) ?_
    (by positivity) ha.1
  intro t k hk
  have hh := pair_diff n (cap_leg ht ho i t k) (cap_leg ha ho i t (n-k))
    (cap_leg_diff ha ht hb hq ho i t k) (cap_leg_diff ha ht hb hq ho i t (n-k))
  refine hh.mono (le_of_eq ?_)
  rw [Nat.cast_sub hk]
  ring

theorem leg_zero (A : Op V) (o : V → ℕ) (i : V) (t : Bool) :
    leg A o i t 0 = c o i t := by simp [leg,nest,normFactor]

theorem leg_one (A : Op V) (o : V → ℕ) (i : V) (t : Bool) :
    leg A o i t 1 = (1/4:ℝ) • comm A (c o i t) := by
  rw [leg,nest_succ]
  have h : normFactor 1 = 1/4 := by norm_num [normFactor,Nat.factorial]
  rw [h]
  rfl

end Slab

end Kondo
