module

public import Kondo.ReturnBin

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Trinomial

open Real

variable {n k : ℕ} {x y z : ℝ}

open DOS
open scoped ComplexConjugate

variable {L N : ℕ} [NeZero N]

theorem root_pow (j : ZMod N) (a : ℕ) : root j ^ a = root (j*(a:ZMod N)) := by
  induction a with
  | zero => simp
  | succ a ih => rw [pow_succ,ih,Nat.cast_add,Nat.cast_one,mul_add,mul_one,root_add]

theorem ortho {a b : ℕ} (ha : a < N) (hb : b < N) :
    (∑ j : ZMod N, root j ^ a * conj (root j ^ b)) = if a = b then (N:ℂ) else 0 := by
  have h (j : ZMod N) : root j ^ a * conj (root j ^ b) = root (j*((a:ZMod N)-(b:ZMod N))) := by
    rw [root_pow,root_pow,mul_sub,sub_eq_add_neg,root_add,root_neg]
  simp_rw [h]
  simp only [char_sum,sub_eq_zero]
  split_ifs with he he' he'
  · rfl
  · have hh := congrArg ZMod.val he
    rw [ZMod.val_natCast_of_lt ha,ZMod.val_natCast_of_lt hb] at hh
    contradiction
  · subst b
    contradiction
  rfl

theorem pairing {i j : ℕ} (hn : n < N) (hi : i ≤ n) (hj : j ≤ n) (a b : ℂ) :
    (∑ x : ZMod N, (a*root x ^ (n-i)) * conj (b*root x ^ (n-j))) =
      if i = j then (N:ℂ)*(a*conj b) else 0 := by
  have hh (x : ZMod N) : (a*root x ^ (n-i)) * conj (b*root x ^ (n-j)) =
      (a*conj b)*(root x ^ (n-i) * conj (root x ^ (n-j))) := by rw [map_mul]; ring
  simp_rw [hh]
  rw [← Finset.mul_sum,ortho (by omega) (by omega)]
  split_ifs <;> first | omega | ring1

end Trinomial

end Kondo
